//! Small causal rolling-window helpers (a value at time t uses only rows at or before t).

use std::collections::{BTreeMap, VecDeque};

use super::sql::bucket;

/// Spread `amount` uniformly over `[start, end)` (seconds) into buckets of `b` seconds.
pub fn spread(into: &mut BTreeMap<i64, f64>, start: f64, end: f64, amount: f64, b: i64) {
    if amount <= 0.0 {
        return;
    }
    let (start, end) = (start.min(end), end.max(start));
    if end - start < 1e-9 {
        *into.entry(bucket(end.floor() as i64, b)).or_default() += amount;
        return;
    }
    let rate = amount / (end - start);
    let mut t = start;
    while t < end {
        let bt = bucket(t.floor() as i64, b);
        let next = ((bt + b) as f64).min(end);
        *into.entry(bt).or_default() += rate * (next - t);
        t = next;
    }
}

/// Median of a slice (NaN-free input assumed).
pub fn median(v: &mut [f64]) -> Option<f64> {
    if v.is_empty() {
        return None;
    }
    v.sort_by(f64::total_cmp);
    let n = v.len();
    Some(if n % 2 == 1 { v[n / 2] } else { (v[n / 2 - 1] + v[n / 2]) / 2.0 })
}

/// Count-based window: keeps the last `cap` items.
pub struct LastN<T> {
    cap: usize,
    pub items: VecDeque<T>,
}

impl<T> LastN<T> {
    pub fn new(cap: usize) -> Self {
        Self { cap: cap.max(1), items: VecDeque::with_capacity(cap + 1) }
    }
    pub fn push(&mut self, x: T) {
        self.items.push_back(x);
        if self.items.len() > self.cap {
            self.items.pop_front();
        }
    }
    pub fn len(&self) -> usize {
        self.items.len()
    }
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spread_conserves_amount_across_buckets() {
        let mut m = BTreeMap::new();
        spread(&mut m, 50.0, 190.0, 140.0, 60);
        assert_eq!(m.len(), 4); // buckets 0, 60, 120, 180
        assert!((m.values().sum::<f64>() - 140.0).abs() < 1e-9);
        assert!((m[&60] - 60.0).abs() < 1e-9);
        assert_eq!(median(&mut [3.0, 1.0, 2.0]), Some(2.0));
    }
}
