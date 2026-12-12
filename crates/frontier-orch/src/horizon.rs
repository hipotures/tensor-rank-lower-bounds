//! Censor-aware fixed CPU-horizon classification (experimental).
//! This estimates direct certification under the observed policy, not an
//! unbiased counterfactual runtime distribution or a full survival model.
use crate::features::N_TOTAL_FEATURES;
use crate::ml::{roc_auc_score, LogisticL2Classifier};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashSet, VecDeque};

const HORIZONS: [usize; 5] = [30, 60, 120, 240, 460];
const MAX_OBSERVATIONS: usize = 4000;

struct Observation {
    family: String,
    features: [f64; N_TOTAL_FEATURES],
    cpu_sec: f64,
    certified: bool,
}

fn label(cpu_sec: f64, certified: bool, horizon: usize) -> Option<f64> {
    if !cpu_sec.is_finite() || cpu_sec < 0.0 {
        return None;
    }
    if certified {
        Some(if cpu_sec <= horizon as f64 { 1.0 } else { 0.0 })
    } else if cpu_sec >= horizon as f64 {
        Some(0.0)
    } else {
        None
    }
}

struct Fitted {
    model: LogisticL2Classifier,
    train_n: usize,
    validation_n: usize,
    auc: f64,
    brier: f64,
    baseline_brier: f64,
}

#[derive(Default)]
struct ArmHistory {
    samples: VecDeque<Observation>,
    models: BTreeMap<usize, Fitted>,
}

fn both_classes(y: &[f64], minimum: usize) -> bool {
    let pos = y.iter().filter(|&&v| v > 0.5).count();
    pos >= minimum && y.len().saturating_sub(pos) >= minimum
}

fn brier_score(y: &[f64], p: &[f64]) -> f64 {
    y.iter().zip(p).map(|(y, p)| (y - p).powi(2)).sum::<f64>() / y.len().max(1) as f64
}

impl ArmHistory {
    fn refit(&mut self) {
        self.models.clear();
        // Keep a recent chronological window. Families present in the
        // validation tail are removed completely from its training prefix.
        let rows: Vec<&Observation> = self
            .samples
            .iter()
            .skip(self.samples.len().saturating_sub(1000))
            .collect();
        if rows.len() < 100 {
            return;
        }
        let cut = rows.len() * 4 / 5;
        let val_families: HashSet<&str> = rows[cut..].iter().map(|r| r.family.as_str()).collect();
        for horizon in HORIZONS {
            let mut train_x = Vec::new();
            let mut train_y = Vec::new();
            let mut val_x = Vec::new();
            let mut val_y = Vec::new();
            for (i, row) in rows.iter().enumerate() {
                let Some(y) = label(row.cpu_sec, row.certified, horizon) else {
                    continue;
                };
                if i < cut {
                    if val_families.contains(row.family.as_str()) {
                        continue;
                    }
                    train_x.push(row.features.as_slice());
                    train_y.push(y);
                } else {
                    val_x.push(row.features.as_slice());
                    val_y.push(y);
                }
            }
            if train_y.len() < 50
                || val_y.len() < 20
                || !both_classes(&train_y, 10)
                || !both_classes(&val_y, 5)
            {
                continue;
            }
            let model = LogisticL2Classifier::fit(&train_x, &train_y, 10.0);
            // Score the same monotone projection as production. All shorter
            // models have the same temporal cut and family exclusions.
            let mut probs = model.predict_proba_batch(&val_x);
            for shorter in self.models.values() {
                for (p, x) in probs.iter_mut().zip(&val_x) {
                    *p = p.max(shorter.model.predict_proba_one(x));
                }
            }
            let auc = roc_auc_score(&val_y, &probs);
            let brier = brier_score(&val_y, &probs);
            let prior = train_y.iter().sum::<f64>() / train_y.len() as f64;
            let baseline_brier = brier_score(&val_y, &vec![prior; val_y.len()]);
            if auc.is_finite() && brier.is_finite() && auc >= 0.65 && brier < baseline_brier {
                self.models.insert(
                    horizon,
                    Fitted {
                        model,
                        train_n: train_y.len(),
                        validation_n: val_y.len(),
                        auc,
                        brier,
                        baseline_brier,
                    },
                );
            }
        }
    }
}

#[derive(Default)]
pub struct HorizonModels {
    arms: BTreeMap<String, ArmHistory>,
}

impl HorizonModels {
    pub fn observe(
        &mut self,
        arm: &str,
        family: String,
        features: [f64; N_TOTAL_FEATURES],
        cpu_sec: f64,
        certified: bool,
    ) {
        if !cpu_sec.is_finite() || cpu_sec < 0.0 || features.iter().any(|v| !v.is_finite()) {
            return;
        }
        let history = self.arms.entry(arm.to_string()).or_default();
        if history.samples.len() >= MAX_OBSERVATIONS {
            history.samples.pop_front();
        }
        history.samples.push_back(Observation {
            family,
            features,
            cpu_sec,
            certified,
        });
    }

    pub fn refit(&mut self) {
        for history in self.arms.values_mut() {
            history.refit();
        }
    }

    pub fn predict(&self, arm: &str, horizon: usize, features: &[f64]) -> Option<f64> {
        if features.len() != N_TOTAL_FEATURES || features.iter().any(|x| !x.is_finite()) {
            return None;
        }
        let models = &self.arms.get(arm)?.models;
        // A requested horizon must itself have passed validation. Enforce
        // monotonicity over available shorter horizons by a running maximum.
        models.get(&horizon)?;
        let p = models
            .range(..=horizon)
            .map(|(_, m)| m.model.predict_proba_one(features))
            .fold(0.0_f64, f64::max);
        p.is_finite().then_some(p)
    }

    pub fn telemetry(&self) -> Value {
        let mut arms = serde_json::Map::new();
        for (arm, history) in &self.arms {
            let mut models = serde_json::Map::new();
            for (h, fit) in &history.models {
                models.insert(
                    h.to_string(),
                    json!({
                        "train_n": fit.train_n, "validation_n": fit.validation_n,
                        "auc": fit.auc, "brier": fit.brier, "baseline_brier": fit.baseline_brier,
                    }),
                );
            }
            arms.insert(
                arm.clone(),
                json!({
                    "observations": history.samples.len(), "calibrated_horizons": models,
                }),
            );
        }
        Value::Object(arms)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn horizon_labels_do_not_turn_early_censoring_into_failure() {
        assert_eq!(label(20.0, true, 30), Some(1.0));
        assert_eq!(label(40.0, true, 30), Some(0.0));
        assert_eq!(label(20.0, false, 30), None);
        assert_eq!(label(30.0, false, 30), Some(0.0));
    }
    #[test]
    fn sparse_history_cannot_route() {
        let mut models = HorizonModels::default();
        models.observe("arm", "family".into(), [0.0; N_TOTAL_FEATURES], 40.0, true);
        models.refit();
        assert_eq!(models.predict("arm", 30, &[0.0; N_TOTAL_FEATURES]), None);
    }

    #[test]
    fn held_out_families_sparse_arms_censoring_and_shift() {
        let mut h = HorizonModels::default();
        for i in 0..200 {
            let mut x = [0.; N_TOTAL_FEATURES];
            x[0] = (i % 2) as f64;
            // Last 40 duplicate the first 40 families. No sample from
            // those families is eligible for training, even if censored.
            let family = (i % 160).to_string();
            h.observe(
                "fit",
                family.clone(),
                x,
                if i % 2 == 0 { 500. } else { 10. },
                i % 2 == 1,
            );
            h.observe(
                "censor",
                family.clone(),
                x,
                if i % 2 == 0 { 35. } else { 10. },
                i % 2 == 1,
            );
            h.observe("degenerate", family.clone(), x, 20., true);
            h.observe(
                "shift",
                family,
                x,
                if (i % 2 == 1) ^ (i >= 160) { 10. } else { 500. },
                true,
            );
        }
        let mut x = [0.; N_TOTAL_FEATURES];
        h.observe("bad", String::new(), x, f64::INFINITY, true);
        h.refit();
        let info = h.telemetry();
        assert_eq!(info["fit"]["calibrated_horizons"]["30"]["train_n"], 120);
        let mut last = 0.;
        for horizon in HORIZONS {
            let p = h.predict("fit", horizon, &x).unwrap();
            assert!(p >= last && p < 0.5);
            last = p;
            assert_eq!(h.predict("degenerate", horizon, &x), None);
            assert_eq!(h.predict("shift", horizon, &x), None);
            assert_eq!(h.predict("bad", horizon, &x), None);
        }
        assert!(h.predict("censor", 30, &x).is_some());
        assert_eq!(h.predict("censor", 60, &x), None);
        x[0] = f64::NAN;
        assert_eq!(h.predict("fit", 60, &x), None);
    }
}
