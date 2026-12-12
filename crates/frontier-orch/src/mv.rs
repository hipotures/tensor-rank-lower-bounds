//! Optional Machina Visualis protocol v1 producer. Only checkpoint data leaves the scheduler.
use rand::RngCore;
use serde_json::{json, Value};
use std::collections::HashMap;
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::thread;

pub struct Publisher {
    tx: Option<crossbeam_channel::Sender<Value>>,
    handle: Option<thread::JoinHandle<()>>,
}

impl Publisher {
    pub fn from_env(run: &Path) -> Option<Self> {
        // A test harness must never send synthetic experiments to a live spool.
        let root = if cfg!(test) {
            std::env::var_os("MV_TEST_SPOOL").map(PathBuf::from)
        } else {
            match configured_spool() {
                Ok(root) => root,
                Err(e) => {
                    errln!("[MV] disabled: cannot read source spool configuration: {e}");
                    return None;
                }
            }
        }?;
        if root.as_os_str().is_empty() {
            return None;
        }
        match Self::start(run.to_owned(), root) {
            Ok(p) => Some(p),
            Err(e) => {
                errln!("[MV] disabled: {e}");
                None
            }
        }
    }

    fn start(run: PathBuf, root: PathBuf) -> io::Result<Self> {
        if !root.is_absolute() || !root.is_dir() {
            return Err(io::Error::other(
                "MV_SPOOL must be an existing absolute directory",
            ));
        }
        let (tx, rx) = crossbeam_channel::bounded::<Value>(4);
        let handle = thread::Builder::new()
            .name("mv-spool".into())
            .spawn(move || {
                let mut streams = HashMap::new();
                for p in rx {
                    for (target, t) in p["targets"].as_object().unwrap() {
                        let result = (|| -> io::Result<()> {
                            if !streams.contains_key(target) {
                                streams.insert(target.clone(), Stream::open(&run, &root, target)?);
                            }
                            streams.get_mut(target).unwrap().emit(&p, target, t)
                        })();
                        if let Err(e) = result {
                            errln!("[MV] {target}: {e}");
                        }
                    }
                }
            })?;
        Ok(Self {
            tx: Some(tx),
            handle: Some(handle),
        })
    }

    pub fn submit(&self, p: &Value) {
        let mut sample = p.clone();
        sample["ts"] = json!(crate::types::utc_iso(true));
        if let Err(e) = self.tx.as_ref().unwrap().try_send(sample) {
            errln!("[MV] dropped checkpoint: {e}");
        }
    }
}

fn configured_spool() -> io::Result<Option<PathBuf>> {
    if let Some(spool) = std::env::var_os("MV_SPOOL") {
        return Ok(Some(PathBuf::from(spool)));
    }
    let Some(home) = std::env::var_os("HOME").filter(|p| !p.is_empty()) else {
        return Ok(None);
    };
    let path = PathBuf::from(home).join(".config/machina-visualis/source.env");
    match File::open(path) {
        Ok(file) => read_spool(BufReader::new(file)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

fn read_spool(config: impl BufRead) -> io::Result<Option<PathBuf>> {
    let mut spool = None;
    for line in config.lines() {
        let line = line?;
        if let Some(path) = line.strip_prefix("MV_SPOOL=") {
            if spool.is_some() {
                return Err(io::Error::other("duplicate MV_SPOOL setting"));
            }
            spool = Some(PathBuf::from(path));
        }
    }
    Ok(spool)
}

#[test]
fn reads_only_spool_from_source_config() {
    let config = b"# Source settings\nMV_SPOOL=/tmp/test spool\nMV_SOURCE_TOKEN=ignored\n";
    assert_eq!(
        read_spool(&config[..]).unwrap(),
        Some(PathBuf::from("/tmp/test spool"))
    );
    assert!(read_spool(&b"MV_SPOOL=/one\nMV_SPOOL=/two\n"[..]).is_err());
    assert_eq!(read_spool(&b"MV_SOURCE_TOKEN=ignored\n"[..]).unwrap(), None);
}

impl Drop for Publisher {
    fn drop(&mut self) {
        self.tx.take();
        if self.handle.take().unwrap().join().is_err() {
            errln!("[MV] writer failed");
        }
    }
}

fn uuid() -> io::Result<String> {
    let mut b = [0u8; 16];
    rand::rngs::OsRng
        .try_fill_bytes(&mut b)
        .map_err(io::Error::other)?;
    b[6] = (b[6] & 15) | 64;
    b[8] = (b[8] & 63) | 128;
    Ok(format!("{:032x}", u128::from_be_bytes(b)))
}

fn publish(path: &Path, doc: &Value) -> io::Result<()> {
    let bytes = serde_json::to_vec(doc)?;
    if bytes.len() > 1 << 20 {
        return Err(io::Error::other("document exceeds 1 MiB"));
    }
    let dir = path.parent().unwrap();
    let tmp = dir.join(format!(".{}.tmp", uuid()?));
    let mut f = File::create_new(&tmp)?;
    let result = (|| {
        f.write_all(&bytes)?;
        f.sync_all()?;
        // Atomic create-if-absent. Only the private temporary link is removed.
        fs::hard_link(&tmp, path)?;
        File::open(dir)?.sync_all()
    })();
    let _ = fs::remove_file(tmp);
    result
}

fn definition(id: &str, target: &str) -> Value {
    let mut dims = vec![json!({"id":"time","type":"time","domain":"temporal"})];
    for (field, unit) in [
        ("closed", "roots"),
        ("roots", "roots"),
        ("pending", "leaves"),
        ("busy", "leaves"),
        ("verified", "records"),
        ("splits", "splits"),
        ("solve", "slots"),
        ("verify", "slots"),
        ("limit", "slots"),
    ] {
        dims.push(json!({"id":field,"type":"integer","domain":"discrete","unit":unit,"nullable":true,"min":0}));
    }
    for (field, unit, precision) in [
        ("weight", "roots", 10),
        ("gain", "roots/CPU-h", 5),
        ("cpu", "CPU-h", 4),
        ("ebf", "children/outcome", 3),
        ("archive", "GiB", 3),
        ("free", "GiB", 3),
        ("scratch", "GiB", 3),
    ] {
        let mut d = json!({"id":field,"type":"number","domain":"continuous","unit":unit,"precision":precision,"nullable":true});
        if field == "gain" {
            d["notation"] = json!("scientific");
        } else {
            d["min"] = json!(0);
        }
        dims.push(d);
    }
    let mut widgets = vec![];
    for (field, title) in [
        ("closed", "Fully closed roots"),
        ("roots", "Total roots"),
        ("verified", "Verified incl. split proofs"),
        ("cpu", "Target CPU hours"),
    ] {
        widgets.push(json!({"id":field,"title":title,"kind":"kpi","datasets":["progress"],"field":field,"reduce":"last"}));
    }
    for (key, title, unit, fields) in [
        (
            "closure",
            "Structural closure · equal child weights",
            "Roots",
            &["weight"][..],
        ),
        (
            "rate",
            "Change since previous checkpoint",
            "Roots/CPU-h",
            &["gain"],
        ),
        ("queue", "Frontier", "Leaves", &["pending", "busy"]),
        ("branching", "Effective branching factor", "EBF", &["ebf"]),
        (
            "slots",
            "Campaign CPU tokens",
            "Slots",
            &["solve", "verify", "limit"],
        ),
        (
            "space",
            "Campaign storage",
            "GiB",
            &["free", "scratch", "archive"],
        ),
    ] {
        let mut series = vec![];
        for &field in fields {
            let mut line = json!({"name":field,"type":"line","datasetIndex":0,"showSymbol":false,"encode":{"x":"time","y":field}});
            if matches!(key, "closure" | "queue" | "slots") {
                line["step"] = json!("end");
            }
            if field == "ebf" {
                line["markLine"] = json!({"data":[{"yAxis":1,"name":"Balance"}]});
            }
            series.push(line);
        }
        let mut axis = json!({"name":unit,"type":"value","scale":true});
        if matches!(key, "queue" | "slots") {
            axis["minInterval"] = json!(1);
        }
        widgets.push(
            json!({"id":key,"title":title,"kind":"chart","datasets":["progress"],
            "option":{"xAxis":{"type":"time"},"yAxis":[axis],"series":series}}),
        );
    }
    widgets.push(
        json!({"id":"state","title":"Latest checkpoint","kind":"table","datasets":["checkpoint"]}),
    );
    json!({"protocol_version":1,"experiment_id":id,"version":1,"title":format!("Frontier · {target}"),
        "description":"Structural weight is advisory. Only the target verdict establishes completion. Busy counts in-flight exploit jobs. Free and scratch show available proof and temporary space.",
        "datasets":[{"id":"progress","mode":"append","dimensions":dims},
        {"id":"checkpoint","mode":"snapshot","dimensions":[{"id":"campaign","type":"string"},{"id":"target","type":"string"},{"id":"controller","type":"string"},{"id":"tier","type":"string","nullable":true}]}],
        "widgets":widgets,"layout":[{"title":"Certified frontier","panels":[
            {"title":"Outcome","columns":4,"widgets":["closed","roots","verified","cpu"]},
            {"title":"Status","columns":1,"widgets":["state"]},
            {"title":"Progress","columns":2,"widgets":["closure","rate","queue","branching"]},
            {"title":"Resources","columns":2,"widgets":["slots","space"]}]}]})
}

struct Stream {
    dir: PathBuf,
    def: Value,
    previous: Option<(f64, f64)>,
}

fn target_measurement_status(campaign: &Value, target: &Value) -> &'static str {
    match (target.as_str(), campaign.as_str()) {
        (Some("SAT" | "UNSAT_LRAT"), _) => "completed",
        (_, Some("COMPLETED")) => "completed",
        (_, Some("UNRESOLVED")) => "failed",
        (Some("ACTIVE"), Some("RUNNING" | "DISK_LOW")) => "running",
        _ => "interrupted",
    }
}

impl Stream {
    fn open(run: &Path, root: &Path, target: &str) -> io::Result<Self> {
        if target.is_empty()
            || !target
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'))
        {
            return Err(io::Error::other("invalid target ID"));
        }
        let identity = run.join(format!(".mv-{target}.json"));
        if !identity.try_exists()? {
            publish(&identity, &json!(uuid()?))?;
        }
        let id: String = serde_json::from_slice(&fs::read(identity)?)?;
        if id.len() != 32 || !id.bytes().all(|c| c.is_ascii_hexdigit()) {
            return Err(io::Error::other("invalid experiment ID"));
        }
        let dir = root.join(&id);
        let def = definition(&id, target);
        fs::create_dir_all(dir.join("definitions"))?;
        fs::create_dir_all(dir.join("pending"))?;
        let path = dir.join("definitions/00000001.json");
        if path.try_exists()? {
            if serde_json::from_slice::<Value>(&fs::read(path)?)? != def {
                return Err(io::Error::other("definition conflict"));
            }
        } else {
            publish(&path, &def)?;
        }
        Ok(Self {
            dir,
            def,
            previous: None,
        })
    }

    fn emit(&mut self, p: &Value, target: &str, t: &Value) -> io::Result<()> {
        let c = &t["certified_closure"];
        let ctrl = &p["adaptive_controller"]["targets"][target];
        let cpu = t["cpu_sec"].as_f64().map(|s| s / 3600.);
        let now = cpu
            .zip(c["closed_weight"].as_f64())
            .filter(|_| c["available"] == true);
        let gain = now
            .zip(self.previous)
            .and_then(|((h, w), (h0, w0))| (h > h0).then(|| (w - w0) / (h - h0)));
        let row = json!({"time":p["ts"],"closed":c["closed_roots"],"roots":c["roots"],
            "weight":c["closed_weight"],"gain":gain,"cpu":cpu,"ebf":ctrl["effective_branching_factor"],
            "pending":t["pending"],"busy":t["in_flight"],"verified":t["total_verified"],"splits":t["recubed"],
            "solve":p["active_solve_tokens"],"verify":p["active_verify_tokens"],"limit":p["max_cpu_slots"],
            "archive":p["lrat_archive_gb"],"free":p["free_disk_gb"],"scratch":p["free_tmp_gb"]});
        let state = json!({"campaign":p["state"],"target":t["status"],"controller":p["controller_mode"],"tier":ctrl["tier_status"]});
        for (dataset, values) in self.def["datasets"]
            .as_array()
            .unwrap()
            .iter()
            .zip([&row, &state])
        {
            validate_row(dataset, values)?;
        }
        let status = target_measurement_status(&p["state"], &t["status"]);
        let mid = uuid()?;
        let doc = json!({"protocol_version":1,"experiment_id":self.def["experiment_id"],"measurement_id":mid,
            "definition_version":1,"observed_at":p["ts"],"status":status,"datasets":{"progress":[row],"checkpoint":[state]}});
        publish(&self.dir.join("pending").join(format!("{mid}.json")), &doc)?;
        self.previous = now;
        Ok(())
    }
}

fn validate_row(dataset: &Value, row: &Value) -> io::Result<()> {
    let dims = dataset["dimensions"].as_array().unwrap();
    if dims.len() != row.as_object().unwrap().len() {
        return Err(io::Error::other("dimension count"));
    }
    for d in dims {
        let key = d["id"].as_str().unwrap();
        let v = row
            .get(key)
            .ok_or_else(|| io::Error::other("missing dimension"))?;
        if v.is_null() && d["nullable"] == true {
            continue;
        }
        let valid = match d["type"].as_str().unwrap() {
            "integer" => v.as_u64().is_some_and(|x| x <= 9_007_199_254_740_991),
            "number" => v
                .as_f64()
                .is_some_and(|x| x.is_finite() && (d["min"].is_null() || x >= 0.)),
            "string" => v.is_string(),
            "time" => v
                .as_str()
                .is_some_and(|s| s.ends_with('Z') && s.len() >= 20),
            _ => false,
        };
        if !valid {
            return Err(io::Error::other(format!("invalid {key}")));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finished_targets_stay_completed_while_campaign_runs() {
        for verdict in ["SAT", "UNSAT_LRAT"] {
            assert_eq!(
                target_measurement_status(&json!("RUNNING"), &json!(verdict)),
                "completed"
            );
        }
        assert_eq!(
            target_measurement_status(&json!("RUNNING"), &json!("ACTIVE")),
            "running"
        );
        assert_eq!(
            target_measurement_status(&json!("STOPPED"), &json!("ACTIVE")),
            "interrupted"
        );
    }

    #[test]
    fn immutable_resume_and_interval_gain() {
        let run = std::env::temp_dir().join(uuid().unwrap());
        fs::create_dir(&run).unwrap();
        let root = run.join("spool");
        let mut s = Stream::open(&run, &root, "demo").unwrap();
        let mut p = json!({"ts":"2026-01-01T10:00:00Z","state":"RUNNING","controller_mode":"active",
            "active_solve_tokens":13,"active_verify_tokens":3,"max_cpu_slots":16,"free_disk_gb":70,"free_tmp_gb":18,"lrat_archive_gb":9});
        let mut t = json!({"status":"ACTIVE","total_verified":10,"pending":24,"in_flight":13,"cpu_sec":3600,
            "certified_closure":{"available":true,"closed_roots":0,"roots":5,"closed_weight":4.9999}});
        s.emit(&p, "demo", &t).unwrap();
        p["ts"] = json!("2026-01-01T10:00:30Z");
        t["cpu_sec"] = json!(4050);
        t["certified_closure"]["closed_weight"] = json!(4.99991);
        s.emit(&p, "demo", &t).unwrap();
        let mut resumed = Stream::open(&run, &root, "demo").unwrap();
        assert_eq!(s.dir, resumed.dir);
        p["ts"] = json!("2026-01-01T10:01:00Z");
        p["state"] = json!("STOPPED");
        resumed.emit(&p, "demo", &t).unwrap();
        t["pending"] = json!(1u64 << 54);
        assert!(resumed.emit(&p, "demo", &t).is_err());
        let mut docs = vec![];
        for entry in fs::read_dir(s.dir.join("pending")).unwrap() {
            let path = entry.unwrap().path();
            assert!(publish(&path, &json!(null)).is_err());
            let doc: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            assert_eq!(
                doc["measurement_id"],
                path.file_stem().unwrap().to_str().unwrap()
            );
            docs.push(doc);
        }
        docs.sort_by_key(|v| v["observed_at"].to_string());
        assert_eq!(docs.len(), 3);
        assert!(docs[0]["datasets"]["progress"][0]["gain"].is_null());
        assert!(
            (docs[1]["datasets"]["progress"][0]["gain"].as_f64().unwrap() - 0.00008).abs() < 1e-12
        );
        assert!(docs[2]["datasets"]["progress"][0]["gain"].is_null());
        assert_eq!(docs[2]["status"], "interrupted");
        if let Some(path) = std::env::var_os("MV_TEST_ARCHIVE") {
            publish(Path::new(&path),&json!({"protocol_version":1,"experiment_id":s.def["experiment_id"],"definitions":[s.def],"measurements":docs})).unwrap();
        }
        let other = Stream::open(&run, &root, "another").unwrap();
        assert_ne!(other.dir, s.dir);
        fs::write(s.dir.join("definitions/00000001.json"), b"{}").unwrap();
        assert!(Stream::open(&run, &root, "demo").is_err());
        fs::remove_dir_all(run).unwrap();
    }
}
