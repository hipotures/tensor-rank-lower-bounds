//! Translate the existing frontier-dash read model into Machina Visualis protocol v1.
//! No second ingestion pipeline, HTTP endpoint, solver hook or campaign writes.
use anyhow::{Context, Result, ensure};
use app::{
    charts::{self, ChartDelta, ChartQuery, Series},
    services::read_model::{self, Kpi},
    time,
};
use clap::Parser;
use serde_json::{Map, Value, json};
use sqlx::sqlite::{SqliteConnectOptions, SqlitePoolOptions};
use std::{
    fs::{self, File},
    io::Write,
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};

#[derive(Parser)]
struct Args {
    #[arg(long, default_value = "frontier-dash.db")]
    db: PathBuf,
    #[arg(long)]
    run: String,
    #[arg(long)]
    target: String,
    #[arg(long, default_value_t = 60)]
    bucket_sec: i64,
    #[arg(long)]
    baseline: Option<String>,
    #[arg(long)]
    baseline_target: Option<String>,
    /// Visualis spool root (accepts VISUALIS_SPOOL or legacy MV_SPOOL).
    #[arg(long)]
    spool: Option<PathBuf>,
    /// Protocol validator binary (defaults to `visualis` or `visualis-protocol` or `mv-protocol`).
    #[arg(long)]
    validator: Option<PathBuf>,
    /// Repeat while the read model changes. Zero publishes once.
    #[arg(long, default_value_t = 0)]
    interval: u64,
}

fn id() -> Result<String> {
    Ok(fs::read_to_string("/proc/sys/kernel/random/uuid")?
        .trim()
        .to_owned())
}

#[derive(Default)]
struct View {
    sets: Vec<Value>,
    widgets: Vec<Value>,
    panels: Vec<Value>,
    rows: Map<String, Value>,
}

impl View {
    fn dataset(&mut self, key: &str, dims: Vec<Value>, rows: Vec<Value>) {
        self.sets
            .push(json!({"id":key,"mode":"snapshot","dimensions":dims}));
        self.rows.insert(key.into(), Value::Array(rows));
    }
    fn panel(&mut self, title: &str, ids: &[&str]) {
        self.panels
            .push(json!({"title":title,"columns":ids.len(),"widgets":ids}));
    }
    fn kpis(&mut self, tiles: &[Kpi]) {
        let mut dims = vec![];
        let mut row = json!({});
        for tile in tiles {
            let key = tile.key;
            let mark = match tile.tone {
                "danger" => "! ",
                "warning" => "▲ ",
                "good" => "✓ ",
                _ => "",
            };
            dims.push(json!({"id":key,"type":"string"}));
            row[key] = json!(format!("{mark}{}", tile.value));
            let label = match key {
                "host" => "Host RAM used / total",
                "storage" => "Archive / free disk",
                _ => tile.label,
            };
            self.widgets.push(json!({"id":key,"kind":"kpi","title":label,"field":key,"reduce":"last","datasets":["tiles"]}));
        }
        self.dataset("tiles", dims, vec![row]);
        for (group, name) in tiles
            .chunks(4)
            .zip(["Target", "Work and storage", "Controller"])
        {
            self.panel(name, &group.iter().map(|k| k.key).collect::<Vec<_>>());
        }
    }

    fn chart(&mut self, c: &ChartDelta, cut: i64) -> Result<()> {
        let timed = c.x_axis.is_time();
        let hor = c.horizontal;
        let mut axes = vec![];
        for (i, a) in c.y_axes.iter().enumerate() {
            let pos = if hor {
                if a.position == "right" {
                    "top"
                } else {
                    "bottom"
                }
            } else {
                a.position
            };
            let mut axis = json!({"name":a.name,"position":pos,"offset":a.offset,"type":"value","scale":timed && a.min.is_none()});
            if let Some(n) = a.min {
                axis["min"] = json!(n);
            }
            if let Some(n) = a.max {
                axis["max"] = json!(n);
            }
            if c.percent && i == 0 {
                axis["max"] = json!(100);
            }
            axes.push(axis);
        }
        let x = if timed {
            json!({"type":"time"})
        } else {
            json!({"type":"category","name":c.x_axis.name,"inverse":hor})
        };
        let (x, y) = if hor {
            (json!(axes), x)
        } else {
            (x, json!(axes))
        };
        let mut sets = vec![];
        let mut series = vec![];
        let empty = Series::line("No observations");
        let sources = if c.series.is_empty() {
            std::slice::from_ref(&empty)
        } else {
            &c.series
        };
        for s in sources {
            // Stable identity even when a new arm sorts ahead of existing arms.
            let name = format!("{}_{}", c.id, hex_name(&s.name));
            let mut dims = vec![
                json!({"id":"x","type":if timed{"time"}else{"string"},"label":c.x_axis.name}),
                json!({"id":"v","type":"number","nullable":true,"label":s.name}),
            ];
            if c.id == "certified_closure" {
                dims[1]["precision"] = json!(8);
            }
            let mut tip = vec!["x".to_string(), "v".to_string()];
            for (i, label) in s.extra_dims.iter().enumerate() {
                let k = format!("e{i}");
                dims.push(json!({"id":k,"type":"number","nullable":true,"label":label}));
                tip.push(k);
            }
            let mut rows = vec![];
            for p in &s.data {
                let key = if timed {
                    json!(time::epoch_to_iso(
                        p[0].as_i64().context("missing epoch")? / 1000
                    ))
                } else {
                    p[0].clone()
                };
                let mut row = json!({"x":key,"v":p[1]});
                for (j, key) in tip.iter().enumerate().skip(2) {
                    row[key] = p.get(j).cloned().unwrap_or_default();
                }
                rows.push(row);
            }
            // Stable history and a short revisable tail keep CPU attribution corrections
            // without appending duplicate buckets to the collector.
            let split = if timed {
                s.data
                    .partition_point(|p| p[0].as_i64().unwrap() < cut * 1000)
            } else {
                0
            };
            let mut parts: Vec<_> = rows[..split]
                .chunks(8192)
                .enumerate()
                .map(|(i, r)| (format!("h{i}"), r))
                .collect();
            let start = if timed && split > 0 && split < rows.len() && s.kind == "line" {
                split - 1
            } else {
                split
            };
            parts.push(("live".into(), &rows[start..]));
            for (suffix, part) in parts {
                let key = format!("{name}_{suffix}");
                let mut line = json!({"name":s.name,"type":s.kind,"datasetIndex":sets.len(),"encode":{"x":if hor{"v"}else{"x"},"y":if hor{"x"}else{"v"},"tooltip":tip}});
                line[if hor { "xAxisIndex" } else { "yAxisIndex" }] = json!(s.y_axis);
                if let Some(stack) = &s.stack {
                    line["stack"] = json!(format!("{stack}_{suffix}"));
                }
                if s.kind == "line" {
                    line["showSymbol"] = json!(!timed);
                    line["lineStyle"] = json!({"type":s.style,"width":if s.area{1.0}else{1.6}});
                    if s.area {
                        line["areaStyle"] = json!({});
                    }
                }
                self.dataset(&key, dims.clone(), part.to_vec());
                sets.push(key);
                series.push(line);
            }
        }
        for m in &c.mark_lines {
            let i = if m.axis == "x" {
                0
            } else {
                series
                    .iter()
                    .position(|s| s[if hor { "xAxisIndex" } else { "yAxisIndex" }] == m.y_axis)
                    .unwrap_or(0)
            };
            let axis = if (m.axis == "x") != hor {
                "xAxis"
            } else {
                "yAxis"
            };
            if series[i]["markLine"].is_null() {
                series[i]["markLine"] = json!({"data":[]});
            }
            series[i]["markLine"]["data"]
                .as_array_mut()
                .unwrap()
                .push(json!({(axis):m.value,"name":m.label,"label":{"show":m.axis!="x"}}));
        }
        self.widgets.push(
            json!({"id":c.id,"kind":"chart","title":c.title,"datasets":sets,
             "option":{"xAxis":x,"yAxis":y,"series":series}}),
        );
        Ok(())
    }
}

fn hex_name(s: &str) -> String {
    // Stable across toolchains. Collisions are rejected by protocol validation.
    let hash = s.bytes().fold(0xcbf29ce484222325u64, |h, b| {
        (h ^ b as u64).wrapping_mul(0x100000001b3)
    });
    format!("{hash:016x}")
}

fn render(
    prev: &Value,
    tiles: &[Kpi],
    charts: &[ChartDelta],
    cut: i64,
    bucket: i64,
) -> Result<(Value, Map<String, Value>)> {
    ensure!(
        tiles.len() == 10 && charts.len() == charts::registry().len(),
        "incomplete dashboard"
    );
    let mut v = View::default();
    v.kpis(tiles);
    let mut notes = vec![];
    for k in tiles {
        notes.push(json!({"panel":k.label,"detail":k.sub,"info":k.title}));
    }
    for c in charts {
        v.chart(c, cut)?;
        for note in &c.notes {
            notes.push(json!({"panel":c.title,"detail":note,"info":null}));
        }
    }
    for (title, range) in [
        ("Frontier", 0..2),
        ("CPU and routing", 2..4),
        ("Paired exploration", 4..5),
        ("Tier-2 calibration", 5..7),
        ("Depth and recubes", 7..10),
        ("Host resources", 10..12),
        ("Branches, proof size and ML accuracy", 12..16),
    ] {
        v.panel(
            title,
            &charts[range].iter().map(|c| c.id).collect::<Vec<_>>(),
        );
    }
    v.dataset(
        "details",
        vec![
            json!({"id":"panel","type":"string"}),
            json!({"id":"detail","type":"string"}),
            json!({"id":"info","type":"string","nullable":true}),
        ],
        notes,
    );
    v.widgets.push(json!({"id":"notes","title":"KPI details and chart notes","kind":"table","datasets":["details"]}));
    v.panel("Details", &["notes"]);
    let mut def = json!({"protocol_version":1,"experiment_id":prev["experiment_id"],"version":prev["version"],"title":prev["title"],
      "description":format!("Frontier · {} min buckets · structural closure is advisory",bucket/60),
      "datasets":v.sets,"widgets":v.widgets,"layout":[{"title":"Frontier dashboard","panels":v.panels}]});
    // Preserve immutable v1 session / run metadata required by visualis-protocol compatibility.
    if let Some(session) = prev.get("session") {
        def["session"] = session.clone();
    }
    if let Some(run_meta) = prev.get("run") {
        def["run"] = run_meta.clone();
    }
    if &def != prev {
        def["version"] = json!(prev["version"].as_u64().context("missing version")? + 1);
    }
    Ok((def, v.rows))
}

// Each snapshot is indivisible. Pack multiple complete datasets into one file.
fn batches(rows: &Map<String, Value>, old: &Map<String, Value>) -> Result<Vec<Value>> {
    let mut out = vec![];
    let mut batch = Map::new();
    let mut size = 0;
    for (k, v) in rows {
        if old.get(k) == Some(v) {
            continue;
        }
        let n = serde_json::to_vec(v)?.len() + k.len() + 5;
        ensure!(n < 1_040_000, "oversized dataset {k}");
        if size + n > 1_040_000 {
            out.push(Value::Object(std::mem::take(&mut batch)));
            size = 0;
        }
        size += n;
        batch.insert(k.clone(), v.clone());
    }
    if !batch.is_empty() {
        out.push(Value::Object(batch));
    }
    Ok(out)
}

struct Staged(PathBuf, PathBuf);
impl Drop for Staged {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}
impl Staged {
    fn new(dest: PathBuf, value: &Value) -> Result<Self> {
        let bytes = serde_json::to_vec(value)?;
        ensure!(bytes.len() <= 1 << 20, "document too large");
        let tmp = dest.with_extension(format!("{}.tmp", id()?));
        let mut f = File::create_new(&tmp)?;
        let staged = Self(tmp, dest);
        f.write_all(&bytes)?;
        f.sync_all()?;
        Ok(staged)
    }
    fn publish(&self) -> Result<()> {
        fs::hard_link(&self.0, &self.1)?;
        File::open(self.1.parent().unwrap())?.sync_all()?;
        Ok(())
    }
}

fn resolve_spool(cli: Option<&PathBuf>) -> Result<PathBuf> {
    if let Some(p) = cli {
        return Ok(p.clone());
    }
    if let Some(p) = std::env::var_os("VISUALIS_SPOOL").filter(|s| !s.is_empty()) {
        return Ok(PathBuf::from(p));
    }
    if let Some(p) = std::env::var_os("MV_SPOOL").filter(|s| !s.is_empty()) {
        return Ok(PathBuf::from(p));
    }
    anyhow::bail!("missing --spool, VISUALIS_SPOOL, or MV_SPOOL");
}

fn validator_command(cli: Option<&PathBuf>) -> (PathBuf, Vec<&'static str>) {
    if let Some(p) = cli {
        let is_wrapper = p
            .file_name()
            .and_then(|s| s.to_str())
            .is_some_and(|n| n == "visualis");
        return (
            p.clone(),
            if is_wrapper {
                vec!["validate"]
            } else {
                Vec::new()
            },
        );
    }
    for (bin, args) in [
        ("visualis", vec!["validate"]),
        ("visualis-protocol", vec![]),
        ("mv-protocol", vec![]),
    ] {
        if Command::new("which")
            .arg(bin)
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return (PathBuf::from(bin), args);
        }
    }
    (PathBuf::from("mv-protocol"), Vec::new())
}

fn send(args: &Args, dir: &Path, def: &Value, changes: Vec<Value>, status: &str) -> Result<()> {
    let version = def["version"].as_u64().unwrap();
    let path = dir.join(format!("definitions/{version:08}.json"));
    let first = if path.try_exists()? {
        ensure!(
            serde_json::from_slice::<Value>(&fs::read(&path)?)? == *def,
            "immutable definition mismatch"
        );
        None
    } else {
        Some(Staged::new(path.clone(), def)?)
    };
    if first.is_none() && changes.is_empty() {
        return Ok(());
    }
    let (val_bin, val_prefix) = validator_command(args.validator.as_ref());
    let mut cmd = Command::new(&val_bin);
    for arg in val_prefix {
        cmd.arg(arg);
    }
    cmd.arg(first.as_ref().map_or(&path, |s| &s.0));
    let mut files = vec![];
    let ts = time::utc_now_iso();
    for data in changes {
        let mid = id()?;
        let m = json!({"protocol_version":1,"definition_version":version,"experiment_id":def["experiment_id"],"observed_at":ts,
            "measurement_id":mid,"status":status,"datasets":data});
        let f = Staged::new(dir.join(format!("pending/{mid}.json")), &m)?;
        cmd.arg(&f.0);
        files.push(f);
    }
    ensure!(cmd.status()?.success(), "visualis/mv-protocol rejected export");
    if let Some(f) = first {
        f.publish()?;
    }
    for f in &files {
        f.publish()?;
    }
    eprintln!(
        "{ts} v{version} · {} files · 10 KPIs · 16 charts",
        files.len()
    );
    Ok(())
}

#[tokio::main(flavor = "current_thread")]
async fn main() -> Result<()> {
    let a = Args::parse();
    ensure!(
        [60, 300, 900].contains(&a.bucket_sec),
        "use a 60, 300 or 900 second bucket"
    );
    ensure!(
        a.target
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_')),
        "invalid target"
    );
    let pool = SqlitePoolOptions::new()
        .max_connections(1)
        .connect_with(SqliteConnectOptions::new().filename(&a.db).read_only(true))
        .await?;
    let (path,): (String,) = sqlx::query_as("SELECT path FROM runs WHERE id=?")
        .bind(&a.run)
        .fetch_one(&pool)
        .await?;
    let experiment: String = serde_json::from_slice(&fs::read(
        Path::new(&path).join(format!(".mv-{}.json", a.target)),
    )?)?;
    ensure!(
        experiment.len() == 32 && experiment.bytes().all(|b| b.is_ascii_hexdigit()),
        "invalid experiment"
    );
    let spool = resolve_spool(a.spool.as_ref())?;
    let dir = spool.join(&experiment);
    let lock = File::open(&dir)?;
    lock.try_lock()
        .context("another publisher for this experiment")?;
    let latest = fs::read_dir(dir.join("definitions"))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|s| s == "json"))
        .max()
        .context("missing producer definition")?;
    let mut prev: Value = serde_json::from_slice(&fs::read(latest)?)?;
    ensure!(
        prev["experiment_id"] == experiment && prev["title"] == format!("Frontier · {}", a.target),
        "wrong experiment"
    );
    let q = ChartQuery {
        run_id: a.run.clone(),
        target_id: a.target.clone(),
        bucket_sec: a.bucket_sec,
        baseline: a.baseline.clone().map(|b| {
            (
                b,
                a.baseline_target
                    .clone()
                    .unwrap_or_else(|| a.target.clone()),
            )
        }),
    };
    let mut last = None;
    let mut old = Map::new();
    loop {
        let rev = read_model::run_rev(&pool, &a.run)
            .await?
            .context("missing run")?;
        if Some(rev) != last {
            let st = charts::sql::latest_status(&pool, &a.run, Some(&a.target))
                .await?
                .context("missing target status")?;
            let ts = time::parse_iso_epoch(st["ts"].as_str().context("missing status time")?)
                .context("invalid time")?;
            let status = match (st["targets"][&a.target]["status"].as_str(), st["state"].as_str()) {
                (Some("SAT" | "UNSAT_LRAT"), _) => "completed",
                (_, Some("COMPLETED")) => "completed",
                (_, Some("UNRESOLVED")) => "failed",
                (Some("ACTIVE"), Some("RUNNING" | "DISK_LOW")) => "running",
                _ => "interrupted",
            };
            let tiles = read_model::kpis(&pool, &a.run, &a.target).await?;
            let charts = charts::snapshot_all(&pool, &q, rev.data_rev).await;
            let (def, rows) = render(&prev, &tiles, &charts, ts / 3600 * 3600, a.bucket_sec)?;
            send(&a, &dir, &def, batches(&rows, &old)?, status)?;
            old = rows;
            prev = def;
            last = Some(rev);
        }
        if a.interval == 0 {
            break;
        }
        tokio::time::sleep(Duration::from_secs(a.interval)).await;
    }
    Ok(())
}
