//! Declarative chart registry.
//!
//! Every chart is one small module implementing [`ChartSpec`] and returning the
//! canonical [`ChartDelta`] JSON shape. The API and the frontend are generic over
//! that shape, so adding a chart is: write one module, add one line to [`registry`].
//! See `AGENTS.md` → "Add a new chart in 3 steps".

use std::future::Future;
use std::pin::Pin;

use serde::Serialize;
use serde_json::{Value, json};
use sqlx::SqlitePool;

pub mod branch_progress;
pub mod certified_closure;
pub mod cpu_pipeline;
pub mod depth_levels;
pub mod explore_speedup;
pub mod frontier;
pub mod host_load_disk;
pub mod host_memory;
pub mod leaf_cpu_quantiles;
pub mod ml_accuracy;
pub mod ml_routing;
pub mod proof_size;
pub mod recube_breakdown;
pub mod refit_calibration;
pub mod refit_features;
pub mod rolling;
pub mod solver_throughput;
pub mod sql;

pub type BoxFuture<'a, T> = Pin<Box<dyn Future<Output = T> + Send + 'a>>;

/// The full list of charts, in display order. Register new charts here.
pub fn registry() -> &'static [&'static dyn ChartSpec] {
    &[
        &frontier::Frontier,
        &certified_closure::CertifiedClosure,
        &cpu_pipeline::CpuPipeline,
        &ml_routing::MlRouting,
        &explore_speedup::ExploreSpeedup,
        &refit_calibration::RefitCalibration,
        &refit_features::RefitFeatures,
        &depth_levels::DepthLevels,
        &leaf_cpu_quantiles::LeafCpuQuantiles,
        &recube_breakdown::RecubeBreakdown,
        &host_memory::HostMemory,
        &host_load_disk::HostLoadDisk,
        &branch_progress::BranchProgress,
        &proof_size::ProofSize,
        &solver_throughput::SolverThroughput,
        &ml_accuracy::MlAccuracy,
    ]
}

/// A chart: identity, static metadata, and one SQL-backed query.
pub trait ChartSpec: Send + Sync {
    fn id(&self) -> &'static str;
    fn meta(&self) -> ChartMeta;
    /// Return the chart's full current state. Time-axis charts must be causal
    /// (a bucket's value depends only on rows at or before it); the registry
    /// then derives tail diffs automatically.
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>>;
}

/// What the client asked for.
#[derive(Debug, Clone)]
pub struct ChartQuery {
    pub run_id: String,
    pub target_id: String,
    pub bucket_sec: i64,
    /// Optional comparison run (and its target, defaulting to `target_id` when present there).
    pub baseline: Option<(String, String)>,
}

#[derive(Debug, Clone, Copy, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ChartKind {
    Timeseries,
    StackedArea,
    Bar,
    DualAxis,
}

#[derive(Debug, Clone, Copy, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Mode {
    Full,
    AppendOrUpdateTail,
}

#[derive(Debug, Clone, Serialize)]
pub struct XAxis {
    /// `time` (x = epoch milliseconds) or `category` (x = label string).
    #[serde(rename = "type")]
    pub kind: &'static str,
    pub name: String,
}

impl XAxis {
    pub fn time() -> Self {
        Self { kind: "time", name: String::new() }
    }
    pub fn category(name: &str) -> Self {
        Self { kind: "category", name: name.into() }
    }
    pub fn is_time(&self) -> bool {
        self.kind == "time"
    }
}

#[derive(Debug, Clone, Serialize, Default)]
pub struct YAxis {
    pub name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub min: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max: Option<f64>,
    /// `left` or `right`.
    pub position: &'static str,
    /// Extra pixel offset for a second axis on the same side.
    pub offset: u32,
}

impl YAxis {
    pub fn left(name: &str) -> Self {
        Self { name: name.into(), position: "left", ..Default::default() }
    }
    pub fn right(name: &str) -> Self {
        Self { name: name.into(), position: "right", ..Default::default() }
    }
    pub fn range(mut self, min: f64, max: f64) -> Self {
        self.min = Some(min);
        self.max = Some(max);
        self
    }
    pub fn offset(mut self, px: u32) -> Self {
        self.offset = px;
        self
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct Series {
    pub name: String,
    /// `line` or `bar`.
    #[serde(rename = "type")]
    pub kind: &'static str,
    pub y_axis: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stack: Option<String>,
    pub area: bool,
    /// `solid`, `dashed` or `dotted`.
    pub style: &'static str,
    /// Names of extra values after `[x, y]` in each point (shown in the tooltip).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub extra_dims: Vec<String>,
    /// Points: `[x, y, extra...]`; `y` may be `null`.
    pub data: Vec<Vec<Value>>,
}

impl Series {
    pub fn line(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            kind: "line",
            y_axis: 0,
            stack: None,
            area: false,
            style: "solid",
            extra_dims: Vec::new(),
            data: Vec::new(),
        }
    }
    pub fn bar(name: impl Into<String>) -> Self {
        Self { kind: "bar", ..Self::line(name) }
    }
    pub fn axis(mut self, i: usize) -> Self {
        self.y_axis = i;
        self
    }
    pub fn stacked(mut self, group: &str) -> Self {
        self.stack = Some(group.into());
        self
    }
    pub fn area(mut self) -> Self {
        self.area = true;
        self
    }
    pub fn dashed(mut self) -> Self {
        self.style = "dashed";
        self
    }
    pub fn dotted(mut self) -> Self {
        self.style = "dotted";
        self
    }
    pub fn extras(mut self, dims: &[&str]) -> Self {
        self.extra_dims = dims.iter().map(|s| s.to_string()).collect();
        self
    }
    /// Append a time point (`x` in epoch seconds; stored as ms).
    pub fn push_t(&mut self, t_sec: i64, y: Option<f64>) {
        self.data.push(vec![json!(t_sec * 1000), num(y)]);
    }
    pub fn push_t_extra(&mut self, t_sec: i64, y: Option<f64>, extra: &[f64]) {
        let mut p = vec![json!(t_sec * 1000), num(y)];
        p.extend(extra.iter().map(|v| num(Some(*v))));
        self.data.push(p);
    }
    pub fn push_cat(&mut self, x: impl Into<String>, y: Option<f64>) {
        self.data.push(vec![json!(x.into()), num(y)]);
    }
}

/// Round to 4 significant decimals and drop non-finite values (keeps payloads small).
pub fn num(v: Option<f64>) -> Value {
    match v {
        Some(x) if x.is_finite() => {
            let r = (x * 10_000.0).round() / 10_000.0;
            if r.fract() == 0.0 && r.abs() < 9.0e15 { json!(r as i64) } else { json!(r) }
        }
        _ => Value::Null,
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct MarkLine {
    /// `x` (vertical line at a time / category) or `y` (horizontal threshold).
    pub axis: &'static str,
    pub value: Value,
    pub label: String,
    pub y_axis: usize,
    /// `threshold`, `target`, `event` or `neutral` (mapped to theme colors).
    pub tone: &'static str,
}

impl MarkLine {
    pub fn y(value: f64, label: &str, y_axis: usize, tone: &'static str) -> Self {
        Self { axis: "y", value: json!(value), label: label.into(), y_axis, tone }
    }
    pub fn x_time(t_sec: i64, label: &str) -> Self {
        Self { axis: "x", value: json!(t_sec * 1000), label: label.into(), y_axis: 0, tone: "event" }
    }
}

/// Static description of a chart (what the panel looks like before data arrives).
#[derive(Debug, Clone)]
pub struct ChartMeta {
    pub title: &'static str,
    pub kind: ChartKind,
    /// Charts with the same group share one dashboard panel (stacked vertically).
    pub group: &'static str,
    pub x_axis: XAxis,
    pub y_axes: Vec<YAxis>,
    /// Render the stack as 100 % shares.
    pub percent: bool,
    /// Category charts only: draw bars horizontally (categories on the vertical axis,
    /// in the order the series data lists them, top to bottom).
    pub horizontal: bool,
}

/// The canonical chart payload: the only shape the frontend understands.
#[derive(Debug, Clone, Serialize)]
pub struct ChartDelta {
    pub id: &'static str,
    pub title: &'static str,
    pub kind: ChartKind,
    pub group: &'static str,
    pub percent: bool,
    pub horizontal: bool,
    pub x_axis: XAxis,
    pub y_axes: Vec<YAxis>,
    pub series: Vec<Series>,
    pub mark_lines: Vec<MarkLine>,
    /// Short summary lines shown under the chart title (e.g. totals, hit rates).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
    pub mode: Mode,
    /// Last bucket start (epoch seconds) present in this chart, if time-based.
    pub cursor_ts: Option<i64>,
    pub data_rev: i64,
    /// How far back (seconds) a new row can change earlier buckets. Causal charts
    /// keep 0; charts that spread a finished job over the buckets it ran in set it
    /// to the longest job, and diffs then re-send that much extra history.
    #[serde(skip)]
    pub lookback_sec: i64,
}

impl ChartDelta {
    pub fn new(id: &'static str, meta: ChartMeta) -> Self {
        Self {
            id,
            title: meta.title,
            kind: meta.kind,
            group: meta.group,
            percent: meta.percent,
            horizontal: meta.horizontal,
            x_axis: meta.x_axis,
            y_axes: meta.y_axes,
            series: Vec::new(),
            mark_lines: Vec::new(),
            notes: Vec::new(),
            mode: Mode::Full,
            cursor_ts: None,
            data_rev: 0,
            lookback_sec: 0,
        }
    }

    fn compute_cursor(&mut self) {
        if !self.x_axis.is_time() {
            return;
        }
        self.cursor_ts = self
            .series
            .iter()
            .filter_map(|s| s.data.last().and_then(|p| p.first()).and_then(Value::as_i64))
            .max()
            .map(|ms| ms / 1000);
    }

    /// Break time-series lines across downtime: between two consecutive points that
    /// straddle a gap `(start, end)` (epoch seconds), insert a `null` point so the
    /// frontend (`connectNulls: false`) draws an empty stretch instead of a straight
    /// segment. The null sits mid-gap, i.e. after the last pre-gap point, so a tail
    /// diff taken from the client's pre-gap cursor still carries it.
    pub fn break_gaps(&mut self, gaps: &[(i64, i64)], bucket_sec: i64) {
        if !self.x_axis.is_time() || gaps.is_empty() {
            return;
        }
        let b = bucket_sec.max(1);
        let gaps_ms: Vec<(i64, i64)> = gaps
            .iter()
            .map(|(s, e)| (s.div_euclid(b) * b * 1000, e.div_euclid(b) * b * 1000))
            .filter(|(s, e)| e > s)
            .collect();
        // Baseline series come from another run on a shifted clock: leave them intact.
        for s in self.series.iter_mut().filter(|s| s.kind == "line" && !s.name.starts_with("baseline ")) {
            let width = 2 + s.extra_dims.len();
            let mut out: Vec<Vec<Value>> = Vec::with_capacity(s.data.len() + gaps_ms.len());
            let mut prev: Option<i64> = None;
            for p in s.data.drain(..) {
                let x = p.first().and_then(Value::as_i64);
                if let (Some(a), Some(c)) = (prev, x) {
                    for (gs, ge) in &gaps_ms {
                        if a <= *gs && c >= *ge {
                            let mut hole = vec![json!((gs + ge) / 2)];
                            hole.resize(width, Value::Null);
                            out.push(hole);
                        }
                    }
                }
                prev = x.or(prev);
                out.push(p);
            }
            s.data = out;
        }
    }

    /// Keep only points at or after `from_sec` (time charts) and mark as a tail update.
    pub fn into_tail(mut self, from_sec: i64) -> Self {
        if !self.x_axis.is_time() {
            return self;
        }
        let from_ms = from_sec * 1000;
        for s in &mut self.series {
            s.data.retain(|p| p.first().and_then(Value::as_i64).is_some_and(|x| x >= from_ms));
        }
        self.mode = Mode::AppendOrUpdateTail;
        self
    }
}

/// Run every registered chart (full state).
pub async fn snapshot_all(pool: &SqlitePool, q: &ChartQuery, data_rev: i64) -> Vec<ChartDelta> {
    // Downtime = no status snapshot for 3 buckets (at least 5 minutes).
    let gaps = sql::status_gaps(pool, &q.run_id, (3 * q.bucket_sec).max(300)).await.unwrap_or_else(|e| {
        tracing::warn!(error = %e, "status gap query failed");
        Vec::new()
    });
    let mut out = Vec::new();
    for spec in registry() {
        match spec.query(pool, q).await {
            Ok(mut d) => {
                d.break_gaps(&gaps, q.bucket_sec);
                d.data_rev = data_rev;
                d.compute_cursor();
                out.push(d);
            }
            Err(e) => tracing::warn!(chart = spec.id(), error = %e, "chart query failed"),
        }
    }
    out
}

/// Run every registered chart and keep only what changed since `since_bucket_ts`.
/// Time charts return the last buckets (re-sending two buckets plus the chart's
/// `lookback_sec`, so rows that revise earlier buckets are included);
/// category/summary charts are returned in full.
pub async fn diff_all(
    pool: &SqlitePool,
    q: &ChartQuery,
    data_rev: i64,
    since_bucket_ts: Option<i64>,
) -> Vec<ChartDelta> {
    let overlap = 2 * q.bucket_sec;
    snapshot_all(pool, q, data_rev)
        .await
        .into_iter()
        .map(|d| match since_bucket_ts {
            Some(since) => {
                let cursor = d.cursor_ts;
                let back = overlap + d.lookback_sec.max(0) + q.bucket_sec;
                let mut t = d.into_tail(since - back);
                t.cursor_ts = cursor;
                t
            }
            None => d,
        })
        .collect()
}
