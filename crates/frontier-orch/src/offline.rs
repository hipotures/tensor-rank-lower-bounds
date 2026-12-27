use crate::cnf::BaseCnfCache;
use crate::features::{
    CausalHistoryTracker, ParentContext, FEATURE_NAMES, N_GROUP_A, N_GROUP_B, N_TOTAL_FEATURES,
};
use crate::ml::{
    mae_score, pr_auc_score, r2_score, roc_auc_score, spearman_rho, top_k_metrics, FastGbdt,
    GbdtLoss, GbdtParams, LogisticL2Classifier, RidgeRegressor,
};
use crate::types::{
    atomic_write_json, parse_iso_epoch, utc_now_iso, RecubeTreeEdge, VerifiedRecord,
};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::time::Instant;

struct HistEvent {
    seq: usize,
    t_finish: f64,
    t_launch: f64,
    branch_tag: String,
    branch_id: usize,
    rec_level: usize,
    cube_lits: Vec<i32>,
    parent_ctx: ParentContext,
    cpu_sec: f64,
    recubed: bool,
    tail: bool,
}

fn read_jsonl_tolerant<T: serde::de::DeserializeOwned>(path: &Path) -> Vec<T> {
    let Ok(txt) = fs::read_to_string(path) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for line in txt.lines() {
        let s = line.trim();
        if s.is_empty() {
            continue;
        }
        if let Ok(item) = serde_json::from_str::<T>(s) {
            out.push(item);
        }
    }
    out
}

fn reconstruct_events(
    repo_root: &Path,
    campaign_dir: &Path,
    tid: &str,
    solver_filter: Option<&str>,
) -> (Vec<HistEvent>, Value) {
    let ver_rows: Vec<VerifiedRecord> =
        read_jsonl_tolerant(&campaign_dir.join(format!("verified_{}.jsonl", tid)));
    let edge_rows: Vec<RecubeTreeEdge> =
        read_jsonl_tolerant(&campaign_dir.join(format!("recube_trees_{}.jsonl", tid)));

    let mut tag_lits: HashMap<String, Vec<i32>> = HashMap::new();
    let mut tag_last_lits: HashMap<String, Vec<i32>> = HashMap::new();
    let mut tag_parent: HashMap<String, String> = HashMap::new();
    let mut tag_parent_edge: HashMap<String, (bool, bool, usize)> = HashMap::new();

    if tid == "kg3_f2_r12" {
        for bid in 0..5 {
            let t = format!("kg3_f2_r12_b{:03}", bid);
            tag_lits.insert(t.clone(), Vec::new());
            tag_last_lits.insert(t.clone(), Vec::new());
            tag_parent.insert(t, String::new());
        }
    } else if tid == "ss3_f2_r10" || tid == "st3_f3_r7" {
        let r10_path =
            repo_root.join("runs/2026-12-06-final-surgical-closers/results/run010_checkpoint.json");
        if let Ok(txt) = fs::read_to_string(&r10_path) {
            if let Ok(v) = serde_json::from_str::<Value>(&txt) {
                let r10_key = if tid == "ss3_f2_r10" {
                    "ss3_f2_r10"
                } else {
                    "st3_pp_f3_r7"
                };
                if let Some(t10) = v.get("targets").and_then(|t| t.get(r10_key)) {
                    for arr_key in ["hard_timeout_specs", "pending_specs"] {
                        if let Some(arr) = t10.get(arr_key).and_then(|a| a.as_array()) {
                            for s in arr {
                                let bt = s
                                    .get("branch_tag")
                                    .and_then(|x| x.as_str())
                                    .unwrap_or("")
                                    .to_string();
                                let cl: Vec<i32> = s
                                    .get("cube_lits")
                                    .and_then(|a| a.as_array())
                                    .map(|a| {
                                        a.iter()
                                            .filter_map(|x| x.as_i64().map(|n| n as i32))
                                            .collect()
                                    })
                                    .unwrap_or_default();
                                tag_lits.insert(bt.clone(), cl.clone());
                                tag_last_lits.insert(bt.clone(), cl);
                                tag_parent.insert(bt, String::new());
                            }
                        }
                    }
                }
            }
        }
    }

    for _ in 0..16 {
        let mut changed = false;
        for e in &edge_rows {
            if let Some(plits) = tag_lits.get(&e.parent_tag).cloned() {
                let is_rec = e.reason.is_some();
                let is_lrat = e.reason.as_deref() == Some("LRAT_SIZE_CAP");
                for (ctag, clits) in e.child_tags.iter().zip(e.cubes.iter()) {
                    if !tag_lits.contains_key(ctag) {
                        let mut combined = plits.clone();
                        combined.extend_from_slice(clits);
                        tag_lits.insert(ctag.clone(), combined);
                        tag_last_lits.insert(ctag.clone(), clits.clone());
                        tag_parent.insert(ctag.clone(), e.parent_tag.clone());
                        tag_parent_edge.insert(ctag.clone(), (is_rec, is_lrat, e.n_cubes));
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let soft_timeout: f64 = match tid {
        "kg3_f2_r12" => 360.0,
        "ss3_f2_r10" => 420.0,
        _ => 600.0,
    };

    let leaf_rows: Vec<&VerifiedRecord> = ver_rows.iter().filter(|r| !r.is_refutation).collect();
    let mut lrat_heavy: Vec<f64> = leaf_rows
        .iter()
        .filter(|r| r.raw_lrat_bytes > 1_500_000_000)
        .map(|r| r.cpu_sec)
        .collect();
    lrat_heavy.sort_by(|a, b| a.total_cmp(b));
    let est_lrat_cap_cpu = if !lrat_heavy.is_empty() {
        lrat_heavy[lrat_heavy.len() / 2]
    } else {
        (soft_timeout * 0.65).min(220.0)
    };

    // Map parent_tag -> parent cpu (for recoubed parents)
    let mut parent_cpu_map: HashMap<String, f64> = HashMap::new();
    for e in &edge_rows {
        if let Some(ref reason) = e.reason {
            let cpu = if reason == "TIMEOUT" {
                soft_timeout
            } else {
                est_lrat_cap_cpu
            };
            parent_cpu_map.insert(e.parent_tag.clone(), cpu);
        }
    }

    let mut events: Vec<HistEvent> = Vec::new();
    let mut seq = 0usize;

    for r in &leaf_rows {
        let Some(cl) = tag_lits.get(&r.branch_tag) else {
            continue;
        };
        let solver_name = if r.solver.is_empty() {
            "cadical-3.1.0"
        } else {
            r.solver.as_str()
        };
        if solver_filter == Some("kissat") && !solver_name.contains("kissat") {
            continue;
        }
        if solver_filter == Some("cadical") && solver_name.contains("kissat") {
            continue;
        }
        let tf = parse_iso_epoch(&r.ts);
        let wall = if r.wall_sec > 0.0 {
            r.wall_sec
        } else {
            r.cpu_sec
        };
        let tl = tf - wall;
        let pt = tag_parent.get(&r.branch_tag).cloned().unwrap_or_default();
        let (p_rec, p_lrat, p_nc) = tag_parent_edge
            .get(&r.branch_tag)
            .copied()
            .unwrap_or((false, false, 16));
        let p_cpu = *parent_cpu_map.get(&pt).unwrap_or(&0.0);
        events.push(HistEvent {
            seq,
            t_finish: tf,
            t_launch: tl,
            branch_tag: r.branch_tag.clone(),
            branch_id: r.branch_id,
            rec_level: r.rec_level,
            cube_lits: cl.clone(),
            parent_ctx: ParentContext {
                parent_tag: pt,
                parent_recubed: p_rec,
                parent_lrat_cap: p_lrat,
                parent_n_cubes: p_nc,
                parent_cpu_sec: p_cpu,
                parent_conflicts: 0,
                last_step_lits: tag_last_lits
                    .get(&r.branch_tag)
                    .cloned()
                    .unwrap_or_default(),
            },
            cpu_sec: r.cpu_sec,
            recubed: false,
            tail: r.cpu_sec > 120.0,
        });
        seq += 1;
    }

    let min_ver_tf = events
        .iter()
        .map(|e| e.t_finish)
        .fold(f64::INFINITY, f64::min);
    let max_ver_tf = events
        .iter()
        .map(|e| e.t_finish)
        .fold(f64::NEG_INFINITY, f64::max);

    for e in &edge_rows {
        let Some(ref reason) = e.reason else {
            continue;
        };
        let Some(cl) = tag_lits.get(&e.parent_tag) else {
            continue;
        };
        let tf = parse_iso_epoch(e.ts.as_deref().unwrap_or(""));
        if solver_filter.is_some() && (tf < min_ver_tf - 600.0 || tf > max_ver_tf + 600.0) {
            continue;
        }
        let cpu = if reason == "TIMEOUT" {
            soft_timeout
        } else {
            est_lrat_cap_cpu
        };
        let tl = tf - cpu - 1.5;
        let pt = tag_parent.get(&e.parent_tag).cloned().unwrap_or_default();
        let (p_rec, p_lrat, p_nc) = tag_parent_edge
            .get(&e.parent_tag)
            .copied()
            .unwrap_or((false, false, 16));
        let p_cpu = *parent_cpu_map.get(&pt).unwrap_or(&0.0);
        events.push(HistEvent {
            seq,
            t_finish: tf,
            t_launch: tl,
            branch_tag: e.parent_tag.clone(),
            branch_id: e.branch_id,
            rec_level: e.rec_level,
            cube_lits: cl.clone(),
            parent_ctx: ParentContext {
                parent_tag: pt,
                parent_recubed: p_rec,
                parent_lrat_cap: p_lrat,
                parent_n_cubes: p_nc,
                parent_cpu_sec: p_cpu,
                parent_conflicts: 0,
                last_step_lits: tag_last_lits
                    .get(&e.parent_tag)
                    .cloned()
                    .unwrap_or_default(),
            },
            cpu_sec: cpu,
            recubed: true,
            tail: true,
        });
        seq += 1;
    }

    // Strict dispatch-time ordering (eliminates completion-time leakage!)
    events.sort_by(|a, b| {
        a.t_launch
            .total_cmp(&b.t_launch)
            .then_with(|| a.rec_level.cmp(&b.rec_level))
            .then_with(|| a.branch_id.cmp(&b.branch_id))
            .then_with(|| a.branch_tag.cmp(&b.branch_tag))
            .then_with(|| a.seq.cmp(&b.seq))
    });

    // Compute empirical direct child CPU sum for fully observed recubed parents
    let ev_by_tag: HashMap<&str, (f64, bool)> = events
        .iter()
        .map(|ev| (ev.branch_tag.as_str(), (ev.cpu_sec, ev.recubed)))
        .collect();
    let mut child_cpu_sums: Vec<f64> = Vec::new();
    let mut child_rec_counts: Vec<f64> = Vec::new();
    for e in &edge_rows {
        if e.reason.is_none() {
            continue;
        }
        if e.child_tags
            .iter()
            .all(|ct| ev_by_tag.contains_key(ct.as_str()))
        {
            let mut s = 0.0;
            let mut r = 0.0;
            for ct in &e.child_tags {
                let (c, rec) = ev_by_tag[ct.as_str()];
                s += c;
                if rec {
                    r += 1.0;
                }
            }
            child_cpu_sums.push(s);
            child_rec_counts.push(r);
        }
    }
    child_cpu_sums.sort_by(|a, b| a.total_cmp(b));
    let mean_ch = if !child_cpu_sums.is_empty() {
        child_cpu_sums.iter().sum::<f64>() / child_cpu_sums.len() as f64
    } else {
        0.0
    };
    let med_ch = if !child_cpu_sums.is_empty() {
        child_cpu_sums[child_cpu_sums.len() / 2]
    } else {
        0.0
    };
    let mean_cr = if !child_rec_counts.is_empty() {
        child_rec_counts.iter().sum::<f64>() / child_rec_counts.len() as f64
    } else {
        0.0
    };

    let n_ver = events.iter().filter(|e| !e.recubed).count();
    let n_rec = events.iter().filter(|e| e.recubed).count();
    let n_tail = events.iter().filter(|e| e.tail).count();

    let meta = json!({
        "n_events": events.len(),
        "n_verified_leaves": n_ver,
        "n_recubed_leaves": n_rec,
        "n_tail_leaves": n_tail,
        "soft_timeout_sec": soft_timeout,
        "est_lrat_cap_cpu_sec": (est_lrat_cap_cpu * 100.0).round() / 100.0,
        "n_fully_observed_recube_parents": child_cpu_sums.len(),
        "mean_direct_children_cpu_sec": (mean_ch * 100.0).round() / 100.0,
        "median_direct_children_cpu_sec": (med_ch * 100.0).round() / 100.0,
        "mean_child_recubes_per_parent": (mean_cr * 1000.0).round() / 1000.0,
    });
    (events, meta)
}

fn eval_30_70(
    rows: &[Vec<f64>],
    y_log: &[f64],
    z_tail: &[f64],
    z_recube: &[f64],
    t_launch: &[f64],
    t_finish: &[f64],
    feat_names: &[&str],
) -> Value {
    let n = rows.len();
    let split = (0.30 * n as f64) as usize;
    let t_split = t_launch[split];

    let mut tr_idx: Vec<usize> = (0..split).filter(|&i| t_finish[i] <= t_split).collect();
    if tr_idx.len() < 50 {
        tr_idx = (0..split).collect();
    }
    let te_idx: Vec<usize> = (split..n).collect();

    let x_tr: Vec<&[f64]> = tr_idx.iter().map(|&i| rows[i].as_slice()).collect();
    let y_tr: Vec<f64> = tr_idx.iter().map(|&i| y_log[i]).collect();
    let z_tr: Vec<f64> = tr_idx.iter().map(|&i| z_tail[i]).collect();

    let x_te: Vec<&[f64]> = te_idx.iter().map(|&i| rows[i].as_slice()).collect();
    let y_te: Vec<f64> = te_idx.iter().map(|&i| y_log[i]).collect();
    let z_te: Vec<f64> = te_idx.iter().map(|&i| z_tail[i]).collect();
    let rec_te: Vec<f64> = te_idx.iter().map(|&i| z_recube[i]).collect();

    let t0 = Instant::now();
    let ridge = RidgeRegressor::fit(&x_tr, &y_tr, 25.0);
    let pred_ridge = ridge.predict_batch(&x_te);
    let ridge_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let t0 = Instant::now();
    let gbdt_reg = FastGbdt::fit(
        &x_tr,
        &y_tr,
        GbdtParams {
            n_estimators: 50,
            learning_rate: 0.08,
            max_depth: 3,
            min_samples_leaf: 25,
            l2_leaf: 8.0,
            n_bins: 20,
            loss: GbdtLoss::Mse,
        },
    );
    let pred_gbdt = gbdt_reg.predict_batch(&x_te);
    let gbdt_reg_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let t0 = Instant::now();
    let logreg = LogisticL2Classifier::fit(&x_tr, &z_tr, 25.0);
    let prob_log = logreg.predict_proba_batch(&x_te);
    let log_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let t0 = Instant::now();
    let gbdt_clf = FastGbdt::fit(
        &x_tr,
        &z_tr,
        GbdtParams {
            n_estimators: 50,
            learning_rate: 0.08,
            max_depth: 3,
            min_samples_leaf: 25,
            l2_leaf: 8.0,
            n_bins: 20,
            loss: GbdtLoss::LogLoss,
        },
    );
    let prob_gbdt = gbdt_clf.predict_batch(&x_te);
    let gbdt_clf_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let unc_y: Vec<f64> = y_te
        .iter()
        .zip(rec_te.iter())
        .filter(|(_, &r)| r < 0.5)
        .map(|(&y, _)| y)
        .collect();
    let unc_r: Vec<f64> = pred_ridge
        .iter()
        .zip(rec_te.iter())
        .filter(|(_, &r)| r < 0.5)
        .map(|(&p, _)| p)
        .collect();
    let unc_g: Vec<f64> = pred_gbdt
        .iter()
        .zip(rec_te.iter())
        .filter(|(_, &r)| r < 0.5)
        .map(|(&p, _)| p)
        .collect();

    let mut reg_imp: Vec<(String, f64)> = feat_names
        .iter()
        .enumerate()
        .map(|(j, &nm)| {
            (
                nm.to_string(),
                (gbdt_reg.feature_gain[j] * 10000.0).round() / 10000.0,
            )
        })
        .collect();
    reg_imp.sort_by(|a, b| b.1.total_cmp(&a.1));
    reg_imp.truncate(10);

    let mut clf_imp: Vec<(String, f64)> = feat_names
        .iter()
        .enumerate()
        .map(|(j, &nm)| {
            (
                nm.to_string(),
                (gbdt_clf.feature_gain[j] * 10000.0).round() / 10000.0,
            )
        })
        .collect();
    clf_imp.sort_by(|a, b| b.1.total_cmp(&a.1));
    clf_imp.truncate(10);

    let r4 = |v: f64| (v * 10000.0).round() / 10000.0;
    let r2 = |v: f64| (v * 100.0).round() / 100.0;

    json!({
        "n_train": tr_idx.len(),
        "n_test": te_idx.len(),
        "test_tail_rate": r4(z_te.iter().sum::<f64>() / z_te.len().max(1) as f64),
        "test_recube_rate": r4(rec_te.iter().sum::<f64>() / rec_te.len().max(1) as f64),
        "regression_ridge": {
            "r2": r4(r2_score(&y_te, &pred_ridge)),
            "r2_uncensored": r4(r2_score(&unc_y, &unc_r)),
            "spearman": r4(spearman_rho(&y_te, &pred_ridge)),
            "mae": r4(mae_score(&y_te, &pred_ridge)),
            "fit_ms": r2(ridge_ms),
        },
        "regression_gbdt": {
            "r2": r4(r2_score(&y_te, &pred_gbdt)),
            "r2_uncensored": r4(r2_score(&unc_y, &unc_g)),
            "spearman": r4(spearman_rho(&y_te, &pred_gbdt)),
            "mae": r4(mae_score(&y_te, &pred_gbdt)),
            "fit_ms": r2(gbdt_reg_ms),
        },
        "classifier_logreg": {
            "roc_auc": r4(roc_auc_score(&z_te, &prob_log)),
            "pr_auc": r4(pr_auc_score(&z_te, &prob_log)),
            "top10pct": top_k_metrics(&z_te, &prob_log, 0.10),
            "fit_ms": r2(log_ms),
        },
        "classifier_gbdt": {
            "roc_auc": r4(roc_auc_score(&z_te, &prob_gbdt)),
            "pr_auc": r4(pr_auc_score(&z_te, &prob_gbdt)),
            "top10pct": top_k_metrics(&z_te, &prob_gbdt, 0.10),
            "fit_ms": r2(gbdt_clf_ms),
        },
        "top_features_reg": reg_imp,
        "top_features_clf": clf_imp,
    })
}

fn eval_rolling_online(
    rows: &[Vec<f64>],
    y_log: &[f64],
    z_tail: &[f64],
    z_recube: &[f64],
    t_launch: &[f64],
    t_finish: &[f64],
    refit_every: usize,
    use_gbdt: bool,
) -> (Value, Vec<f64>, Vec<f64>) {
    let n = rows.len();
    let start = refit_every.min((n / 5).max(100));
    let mut pred_y = vec![f64::NAN; n];
    let mut prob_tail = vec![f64::NAN; n];
    let mut prob_recube = vec![f64::NAN; n];
    let mut fit_ms: Vec<f64> = Vec::new();

    let mut k = start;
    while k < n {
        let end = (k + refit_every).min(n);
        let t_blk = t_launch[k];
        let tr_idx: Vec<usize> = (0..k).filter(|&i| t_finish[i] <= t_blk).collect();
        if tr_idx.len() < 40 {
            k = end;
            continue;
        }
        let x_tr: Vec<&[f64]> = tr_idx.iter().map(|&i| rows[i].as_slice()).collect();
        let y_tr: Vec<f64> = tr_idx.iter().map(|&i| y_log[i]).collect();
        let zt_tr: Vec<f64> = tr_idx.iter().map(|&i| z_tail[i]).collect();
        let zr_tr: Vec<f64> = tr_idx.iter().map(|&i| z_recube[i]).collect();
        let x_blk: Vec<&[f64]> = (k..end).map(|i| rows[i].as_slice()).collect();

        let t0 = Instant::now();
        let (py, pt, pr) = if use_gbdt {
            let reg = FastGbdt::fit(
                &x_tr,
                &y_tr,
                GbdtParams {
                    n_estimators: 45,
                    learning_rate: 0.08,
                    max_depth: 3,
                    min_samples_leaf: 20,
                    l2_leaf: 8.0,
                    n_bins: 20,
                    loss: GbdtLoss::Mse,
                },
            );
            let ct = FastGbdt::fit(
                &x_tr,
                &zt_tr,
                GbdtParams {
                    n_estimators: 45,
                    learning_rate: 0.08,
                    max_depth: 3,
                    min_samples_leaf: 20,
                    l2_leaf: 8.0,
                    n_bins: 20,
                    loss: GbdtLoss::LogLoss,
                },
            );
            let cr = FastGbdt::fit(
                &x_tr,
                &zr_tr,
                GbdtParams {
                    n_estimators: 45,
                    learning_rate: 0.08,
                    max_depth: 3,
                    min_samples_leaf: 20,
                    l2_leaf: 8.0,
                    n_bins: 20,
                    loss: GbdtLoss::LogLoss,
                },
            );
            (
                reg.predict_batch(&x_blk),
                ct.predict_batch(&x_blk),
                cr.predict_batch(&x_blk),
            )
        } else {
            let reg = RidgeRegressor::fit(&x_tr, &y_tr, 25.0);
            let ct = LogisticL2Classifier::fit(&x_tr, &zt_tr, 25.0);
            let cr = LogisticL2Classifier::fit(&x_tr, &zr_tr, 25.0);
            (
                reg.predict_batch(&x_blk),
                ct.predict_proba_batch(&x_blk),
                cr.predict_proba_batch(&x_blk),
            )
        };
        fit_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
        for (off, idx) in (k..end).enumerate() {
            pred_y[idx] = py[off];
            prob_tail[idx] = pt[off];
            prob_recube[idx] = pr[off];
        }
        k = end;
    }

    let mut ym = Vec::new();
    let mut pm = Vec::new();
    let mut ztm = Vec::new();
    let mut ptm = Vec::new();
    let mut zrm = Vec::new();
    let mut prm = Vec::new();
    let mut unc_y = Vec::new();
    let mut unc_p = Vec::new();

    for i in 0..n {
        if !pred_y[i].is_nan() {
            ym.push(y_log[i]);
            pm.push(pred_y[i]);
            ztm.push(z_tail[i]);
            ptm.push(prob_tail[i]);
            zrm.push(z_recube[i]);
            prm.push(prob_recube[i]);
            if z_recube[i] < 0.5 {
                unc_y.push(y_log[i]);
                unc_p.push(pred_y[i]);
            }
        }
    }

    let mean_ms = if !fit_ms.is_empty() {
        fit_ms.iter().sum::<f64>() / fit_ms.len() as f64
    } else {
        0.0
    };
    let max_ms = fit_ms.iter().copied().fold(0.0f64, f64::max);
    let r4 = |v: f64| (v * 10000.0).round() / 10000.0;
    let r2 = |v: f64| (v * 100.0).round() / 100.0;

    let summary = json!({
        "n_oos": ym.len(),
        "refit_every": refit_every,
        "n_refits": fit_ms.len(),
        "mean_3model_refit_ms": r2(mean_ms),
        "max_3model_refit_ms": r2(max_ms),
        "regression": {
            "r2": r4(r2_score(&ym, &pm)),
            "r2_uncensored": r4(r2_score(&unc_y, &unc_p)),
            "spearman": r4(spearman_rho(&ym, &pm)),
            "mae": r4(mae_score(&ym, &pm)),
        },
        "tail_classifier": {
            "base_rate": r4(ztm.iter().sum::<f64>() / ztm.len().max(1) as f64),
            "roc_auc": r4(roc_auc_score(&ztm, &ptm)),
            "pr_auc": r4(pr_auc_score(&ztm, &ptm)),
            "top10pct": top_k_metrics(&ztm, &ptm, 0.10),
        },
        "recube_classifier": {
            "base_rate": r4(zrm.iter().sum::<f64>() / zrm.len().max(1) as f64),
            "roc_auc": r4(roc_auc_score(&zrm, &prm)),
            "pr_auc": r4(pr_auc_score(&zrm, &prm)),
            "top10pct": top_k_metrics(&zrm, &prm, 0.10),
        },
    });
    (summary, prob_tail, prob_recube)
}

fn simulate_counterfactuals(
    y_cpu: &[f64],
    z_recube: &[f64],
    prob_recube: &[f64],
    est_children_cost: f64,
) -> Value {
    let mut cpu = Vec::new();
    let mut rec = Vec::new();
    let mut pr = Vec::new();
    for i in 0..y_cpu.len() {
        if !prob_recube[i].is_nan() {
            cpu.push(y_cpu[i]);
            rec.push(z_recube[i] > 0.5);
            pr.push(prob_recube[i]);
        }
    }
    let total_base: f64 = cpu.iter().sum();

    let mut early_rows: Vec<Value> = Vec::new();
    let mut best_er_net = f64::NEG_INFINITY;
    let mut best_er = Value::Null;
    for &tau in &[0.30, 0.40, 0.50, 0.60, 0.70, 0.80, 0.90] {
        let mut n_trig = 0usize;
        let mut tp = 0usize;
        let mut fp = 0usize;
        let mut saved_tp = 0.0;
        let mut fp_extra = 0.0;
        let mut exact_net = 0.0;
        for i in 0..cpu.len() {
            if pr[i] >= tau {
                n_trig += 1;
                if rec[i] {
                    tp += 1;
                    saved_tp += cpu[i];
                    exact_net += cpu[i];
                } else {
                    fp += 1;
                    fp_extra += (est_children_cost - cpu[i]).max(0.0);
                    exact_net += cpu[i] - est_children_cost;
                }
            }
        }
        let row = json!({
            "tau": tau,
            "n_triggered": n_trig,
            "tp": tp,
            "fp": fp,
            "precision": if n_trig > 0 { ((tp as f64 / n_trig as f64) * 10000.0).round() / 10000.0 } else { 0.0 },
            "tp_cpu_saved_sec": (saved_tp * 10.0).round() / 10.0,
            "fp_extra_cost_sec": (fp_extra * 10.0).round() / 10.0,
            "net_cpu_saved_sec": (exact_net * 10.0).round() / 10.0,
            "net_pct_of_baseline": ((100.0 * exact_net / total_base.max(1.0)) * 1000.0).round() / 1000.0,
        });
        if exact_net > best_er_net {
            best_er_net = exact_net;
            best_er = row.clone();
        }
        early_rows.push(row);
    }

    let mut dyn_rows: Vec<Value> = Vec::new();
    let mut best_dt_net = f64::NEG_INFINITY;
    let mut best_dt = Value::Null;
    for &t_short in &[90.0, 120.0, 180.0] {
        for &tau in &[0.20, 0.30, 0.40, 0.50, 0.60] {
            let mut n_trig = 0usize;
            let mut aff_tp = 0usize;
            let mut aff_fp = 0usize;
            let mut saved_tp = 0.0;
            let mut fp_net = 0.0;
            for i in 0..cpu.len() {
                if pr[i] >= tau {
                    n_trig += 1;
                    if cpu[i] > t_short {
                        if rec[i] {
                            aff_tp += 1;
                            saved_tp += cpu[i] - t_short;
                        } else {
                            aff_fp += 1;
                            fp_net += (cpu[i] - t_short) - est_children_cost;
                        }
                    }
                }
            }
            let exact_net = saved_tp + fp_net;
            let row = json!({
                "t_short_sec": t_short,
                "tau": tau,
                "n_triggered": n_trig,
                "affected_tp": aff_tp,
                "affected_fp": aff_fp,
                "tp_cpu_saved_sec": (saved_tp * 10.0).round() / 10.0,
                "fp_net_delta_sec": (fp_net * 10.0).round() / 10.0,
                "net_cpu_saved_sec": (exact_net * 10.0).round() / 10.0,
                "net_pct_of_baseline": ((100.0 * exact_net / total_base.max(1.0)) * 1000.0).round() / 1000.0,
            });
            if exact_net > best_dt_net {
                best_dt_net = exact_net;
                best_dt = row.clone();
            }
            dyn_rows.push(row);
        }
    }

    json!({
        "n_oos_leaves": cpu.len(),
        "baseline_total_cpu_sec": (total_base * 10.0).round() / 10.0,
        "assumed_children_cost_per_fp_sec": (est_children_cost * 10.0).round() / 10.0,
        "early_recube_sweep": early_rows,
        "dynamic_soft_timeout_sweep": dyn_rows,
        "best_early_recube": best_er,
        "best_dynamic_timeout": best_dt,
    })
}

fn audit_one_target(
    repo_root: &Path,
    campaign_dir: &Path,
    cache: &BaseCnfCache,
    tid: &str,
    label: &str,
    solver_filter: Option<&str>,
) -> Result<Value, String> {
    outln!(
        "\n=== [eval-offline] Auditing {} (strict dispatch-time causality) ===",
        label
    );
    let (events, data_meta) = reconstruct_events(repo_root, campaign_dir, tid, solver_filter);
    let n = events.len();
    outln!(
        "  Reconstructed {} leaves (verified={}, recubed={}, tail={})",
        n,
        data_meta["n_verified_leaves"],
        data_meta["n_recubed_leaves"],
        data_meta["n_tail_leaves"]
    );

    if n < 100 {
        return Ok(json!({
            "target_id": label,
            "data_meta": data_meta,
            "note": "Insufficient historical non-refutation leaves for offline ML audit.",
        }));
    }

    let mut used_bids: Vec<usize> = events
        .iter()
        .map(|e| e.branch_id)
        .collect::<HashSet<_>>()
        .into_iter()
        .collect();
    used_bids.sort_unstable();
    let t_setup = Instant::now();
    cache.preload_target_branches(tid, &used_bids, true)?;
    let setup_sec = t_setup.elapsed().as_secs_f64();

    // Sort indices by t_finish so we ONLY ingest events finished BEFORE leaf i launched!
    let mut finish_order: Vec<usize> = (0..n).collect();
    finish_order.sort_by(|&a, &b| events[a].t_finish.total_cmp(&events[b].t_finish));
    let mut fin_ptr = 0usize;

    let mut tracker = CausalHistoryTracker::default();
    let mut x_a: Vec<Vec<f64>> = Vec::with_capacity(n);
    let mut x_ab: Vec<Vec<f64>> = Vec::with_capacity(n);
    let mut x_abc: Vec<Vec<f64>> = Vec::with_capacity(n);
    let mut y_log = Vec::with_capacity(n);
    let mut y_cpu = Vec::with_capacity(n);
    let mut z_tail = Vec::with_capacity(n);
    let mut z_recube = Vec::with_capacity(n);
    let mut t_launch = Vec::with_capacity(n);
    let mut t_finish = Vec::with_capacity(n);

    let mut ab_ns = 0u128;
    let mut bcp_ns = 0u128;

    for ev in &events {
        while fin_ptr < n && events[finish_order[fin_ptr]].t_finish <= ev.t_launch {
            let ej = &events[finish_order[fin_ptr]];
            tracker.record_completion(
                &ej.parent_ctx.parent_tag,
                ej.branch_id,
                ej.rec_level,
                ej.cpu_sec,
                ej.recubed,
            );
            fin_ptr += 1;
        }
        let bd = cache.get(tid, ev.branch_id, true)?;
        let t0 = Instant::now();
        let (mut feat, _) = tracker.extract_features(
            &bd,
            &bd.bcp0,
            ev.branch_id,
            &ev.branch_tag,
            ev.rec_level,
            &ev.cube_lits,
            &ev.parent_ctx,
            false,
        );
        ab_ns += t0.elapsed().as_nanos();

        let tb0 = Instant::now();
        let bp = bd.bcp0.probe(&ev.cube_lits);
        bcp_ns += tb0.elapsed().as_nanos();

        feat[37] = bp.conflict;
        feat[38] = bp.propagated_count;
        feat[39] = bp.prop_ratio;
        feat[40] = bp.vars_left;
        feat[41] = bp.clauses_left;
        feat[42] = bp.bin_clause_ratio;
        feat[43] = bp.tern_clause_ratio;
        feat[44] = bp.clause_var_ratio;

        x_a.push(feat[0..N_GROUP_A].to_vec());
        x_ab.push(feat[0..(N_GROUP_A + N_GROUP_B)].to_vec());
        x_abc.push(feat[0..N_TOTAL_FEATURES].to_vec());
        y_cpu.push(ev.cpu_sec);
        y_log.push((1.0 + ev.cpu_sec.max(0.0)).ln());
        z_tail.push(if ev.tail { 1.0 } else { 0.0 });
        z_recube.push(if ev.recubed { 1.0 } else { 0.0 });
        t_launch.push(ev.t_launch);
        t_finish.push(ev.t_finish);
    }

    let ab_us = ab_ns as f64 / (n.max(1) as f64) / 1000.0;
    let bcp_us = bcp_ns as f64 / (n.max(1) as f64) / 1000.0;
    outln!(
        "  Rust feature latency: Tree+Alg={:.3} us ({:.5} ms/leaf) | Native BCP-0={:.1} us ({:.4} ms/leaf)",
        ab_us,
        ab_us / 1000.0,
        bcp_us,
        bcp_us / 1000.0
    );

    let ablations: [(&str, &Vec<Vec<f64>>, &[&str]); 3] = [
        ("A_tree_causal", &x_a, &FEATURE_NAMES[0..N_GROUP_A]),
        (
            "AB_tree_causal_algebraic",
            &x_ab,
            &FEATURE_NAMES[0..(N_GROUP_A + N_GROUP_B)],
        ),
        ("ABC_plus_bcp0", &x_abc, &FEATURE_NAMES[0..N_TOTAL_FEATURES]),
    ];

    let mut split_map = serde_json::Map::new();
    let mut roll_map = serde_json::Map::new();
    let mut cf_map = serde_json::Map::new();

    let mut sorted_cpu = y_cpu.clone();
    sorted_cpu.sort_by(|a, b| a.total_cmp(b));
    let med_cpu = sorted_cpu[sorted_cpu.len() / 2];
    let est_child_cost = data_meta["mean_direct_children_cpu_sec"]
        .as_f64()
        .unwrap_or(0.0)
        .max(16.0 * med_cpu);

    for (name, rows, fnames) in ablations {
        let s30 = eval_30_70(
            rows, &y_log, &z_tail, &z_recube, &t_launch, &t_finish, fnames,
        );
        let (r_gbdt, _, pr_gbdt) = eval_rolling_online(
            rows, &y_log, &z_tail, &z_recube, &t_launch, &t_finish, 250, true,
        );
        let (r_ridge, _, _) = eval_rolling_online(
            rows, &y_log, &z_tail, &z_recube, &t_launch, &t_finish, 250, false,
        );

        outln!(
            "  [{}] 30/70 GBDT: R2={:.3}, rho={:.3}, tail_AUC={:.3} ({:.1}ms) | Rolling GBDT: R2={:.3}, rho={:.3}, tail_AUC={:.3}, recube_AUC={:.3} (3-model refit={:.1}ms)",
            name,
            s30["regression_gbdt"]["r2"].as_f64().unwrap_or(0.0),
            s30["regression_gbdt"]["spearman"].as_f64().unwrap_or(0.0),
            s30["classifier_gbdt"]["roc_auc"].as_f64().unwrap_or(0.0),
            s30["regression_gbdt"]["fit_ms"].as_f64().unwrap_or(0.0),
            r_gbdt["regression"]["r2"].as_f64().unwrap_or(0.0),
            r_gbdt["regression"]["spearman"].as_f64().unwrap_or(0.0),
            r_gbdt["tail_classifier"]["roc_auc"].as_f64().unwrap_or(0.0),
            r_gbdt["recube_classifier"]["roc_auc"].as_f64().unwrap_or(0.0),
            r_gbdt["mean_3model_refit_ms"].as_f64().unwrap_or(0.0),
        );

        if name != "A_tree_causal" {
            cf_map.insert(
                name.to_string(),
                json!({
                    "direct_children_cost_model": simulate_counterfactuals(&y_cpu, &z_recube, &pr_gbdt, est_child_cost),
                    "conservative_2x_subtree_cost_model": simulate_counterfactuals(&y_cpu, &z_recube, &pr_gbdt, 2.0 * est_child_cost),
                }),
            );
        }
        split_map.insert(name.to_string(), s30);
        roll_map.insert(
            name.to_string(),
            json!({ "gbdt": r_gbdt, "ridge": r_ridge }),
        );
    }

    if let Some(abc_cf) = cf_map.get("ABC_plus_bcp0") {
        let er = &abc_cf["direct_children_cost_model"]["best_early_recube"];
        let dt = &abc_cf["direct_children_cost_model"]["best_dynamic_timeout"];
        outln!(
            "  [Counterfactual ABC+BCP0] best early_recube: net={:+.2}% (tau={}, TP={}, FP={}) | best dyn_timeout: net={:+.2}% (t={}s, tau={}, TP={}, FP={})",
            er["net_pct_of_baseline"].as_f64().unwrap_or(0.0),
            er["tau"],
            er["tp"],
            er["fp"],
            dt["net_pct_of_baseline"].as_f64().unwrap_or(0.0),
            dt["t_short_sec"],
            dt["tau"],
            dt["affected_tp"],
            dt["affected_fp"],
        );
    }

    Ok(json!({
        "target_id": label,
        "data_meta": data_meta,
        "feature_timing": {
            "base_setup_sec": (setup_sec * 1000.0).round() / 1000.0,
            "ab_ms_per_leaf": (ab_us / 1000.0 * 100000.0).round() / 100000.0,
            "bcp0_ms_per_leaf": (bcp_us / 1000.0 * 10000.0).round() / 10000.0,
        },
        "chronological_30_70": Value::Object(split_map),
        "rolling_online_250": Value::Object(roll_map),
        "counterfactuals": Value::Object(cf_map),
    }))
}

pub fn run_eval_offline(
    repo_root: &Path,
    campaign_dir: &Path,
    specs_cache_dir: &Path,
    base_cache_dir: &Path,
    out_path: &Path,
    live_kissat_dir: Option<&Path>,
) -> Result<(), String> {
    let t0 = Instant::now();
    let cache = BaseCnfCache::new(
        repo_root.to_path_buf(),
        specs_cache_dir.to_path_buf(),
        base_cache_dir.to_path_buf(),
    );

    let mut targets = serde_json::Map::new();
    for tid in ["kg3_f2_r12", "ss3_f2_r10", "st3_f3_r7"] {
        let res = audit_one_target(repo_root, campaign_dir, &cache, tid, tid, None)?;
        targets.insert(tid.to_string(), res);
    }
    if let Some(kdir) = live_kissat_dir {
        if kdir.exists() {
            let res = audit_one_target(
                repo_root,
                kdir,
                &cache,
                "kg3_f2_r12",
                "kg3_f2_r12_run018_kissat",
                Some("kissat"),
            )?;
            targets.insert("kg3_f2_r12_run018_kissat".to_string(), res);
        }
    }

    let report = json!({
        "generated_utc": utc_now_iso(),
        "engine": "rust-frontier-orch",
        "campaign_dir": campaign_dir.display().to_string(),
        "causality_mode": "strict_dispatch_time (t_finish <= t_launch)",
        "total_wall_sec": (t0.elapsed().as_secs_f64() * 100.0).round() / 100.0,
        "targets": Value::Object(targets),
    });

    atomic_write_json(out_path, &report, false)
        .map_err(|e| format!("Failed writing {}: {}", out_path.display(), e))?;
    outln!(
        "\nSaved Phase 1 offline audit to {} in {:.2}s",
        out_path.display(),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}
