# RUN023 at 14:04 UTC on 12 December

The stopped checkpoint has 22,040 verified records, 4,339 unresolved tasks, no hard timeouts and no jobs in flight. All five roots remain open. Measured structural weight rose from 4.9999197125434875 to 4.999933823943138 over 70.39 target CPU-hours. This corresponds to approximately 2.00 × 10⁻⁷ root weight per CPU-hour. The queue grew by 1,628 tasks. The 1,002 new verified records comprise 344 ordinary leaves and 658 coverage obligations. The live audit replayed 656 coverage proofs and the stopped audit replayed the final two. No ordinary archives are required by the current retention policy.

## Timeout policy

[Direct recheck](tail-direct.json) sampled 16 level-nine KG3 parents which had already timed out at 230 seconds under the small-proof Kissat arm. Using the same solver arm, 460 seconds and no further splitting closed two with verified proofs. The other 14 remained censored. The direct panel consumed 7,474 CPU seconds over 603.77 wall seconds, effective parallelism 12.38. Structural gain was 3.59 × 10⁻⁸ root weight per CPU-hour. These selected failures cannot estimate the causal effect on all leaves. Some low priority compilation and tests overlapped this panel.

Keep automatic timeout selection. The new opt-in `--no-timeout-shortening` prevents both the half-budget decision and predictive early splitting. It retains explicit extensions, specialist handoffs, exploration budgets and proof limits. It changes no proof encoding or campaign files.

## Resume history and display

The controller now reconstructs the recent branching window from up to 200 timestamp-ordered ordinary completions and reason-coded splits, excluding coverage. Ties at second precision can affect the oldest item. The last 200 events in this checkpoint comprise 142 four-way splits and 58 ordinary completions, giving EBF 2.84. Fresh learning still skips rehydration.

The dashboard shows the number of fully closed roots and the recent change in root weight divided by the change in target CPU-hours over the previous hour. Missing endpoints, resets and unsupported history suppress the recent rate. The chart retains the cumulative rate and gives more precision in the tooltip. Restart the dashboard process separately for the rebuilt embedded assets.

## Split decisions

The [one-generation trial](tail-splits.json) used the same 16 previous timeout parents plus 16 level-nine parents with earlier certification CPU between 6 and 60 seconds. Each attempt had five wall seconds. Both arms closed two entire parents and verified 30 split coverage proofs. With four children the trial consumed 720.61 CPU s and achieved 1.117 × 10⁻⁶ root weight/CPU-h. With two children it consumed 425.14 CPU s and achieved 1.325 × 10⁻⁶, a gain of 18.6%. Effective parallelism was 14.94 and 13.74 respectively.

The faster rate came with less total partial closure (4.5 versus 6.75 normalized parent units). For the 16 earlier timeouts alone the binary variant scored zero versus 0.5 units for four-way. The samples cover branches 0 and 1 only. A separate low-priority audit was also running during part of the split comparison. Treat the result as provisional. Monitor the trailing rate on a comparable mixture of depths. Disable `--adaptive-binary-recube` if it regresses. The adaptive policy selects binary only under auto depth with at least 64 pending, level at least 3, at least 20 recent outcomes and EBF at least 1.

## Launch decision

Use `bash tools/resume_frontier.sh 023 --start` with the rebuilt binary. The [12-second capacity checks](tail-slots.json) on copies observed 15 occupied slots in all three samples at four verifiers and 16 in all three at three verifiers. With the latter limit and adaptive binary all 17 ordinary dispatch decisions chose depth one. Each trial verified only one leaf. These checks measure capacity, not sustained performance. The DIMACS preflight overlapped the later capacity trials. No proof caps or free space floors were lowered. The current disk budget may change.

## Reproduction

Use an isolated copy of the stopped directory matching the source SHA in the manifests. The first direct measurement used the prior release (hash recorded) in shadow mode to hold the solver and timeout fixed. Its root weighting was derived from the recorded completion mask after the trial. New reproductions also log per-attempt CPU. The following commands use the rebuilt release. Keep work and tmpfs separate.

```bash
bin=crates/frontier-orch/target/release/frontier-orch
w=$(mktemp -d "$PWD/work/kg3-review-XXXXXXXX")
export TMPDIR="$w"
cp -a "$COPY23/target_specs_cache" "$w/specs"
python3 tools/check_frontier_tail.py --binary "$bin" --source "$COPY23" --specs "$w/specs" --out "$w/direct.json" --direct
python3 tools/check_frontier_tail.py --binary "$bin" --source "$COPY23" --specs "$w/specs" --out "$w/splits.json"
python3 tools/benchmark_frontier_resume.py --binary "$bin" --tail-test --run023 "$COPY23" --out "$w/slots.json" --seconds 12
```
