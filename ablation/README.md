# Which circuit delivers the pairs?

The same receiver faces two sources with the same clock, pilot, readout errors and all-input risk budget. At 32,768 inputs it has 32 frames of 1,024 pairs, with a 176-sign pilot in the first frame. The delayed source has stationary phase errors with lag eight and reversal probability 0.02. The second source applies independent one-sided Pauli X flips with probability 0.135 per pair. Both calculations assume ideal gates and nine reads of each projected local bit with independent error probability 0.01 per read.

The event counted at threshold $r$ is that **at least $r$ pairs are released and the entire delivery passes**. The rate theorem concerns the large-sample limit. The finite guarantees below use the specific source laws.

| Choice after the first short report | Delayed phase source, pairs guaranteed at 99% | Independent X flips, largest 99% threshold |
|---|---:|---:|
| Filter on every frame | 4,680 | 0 |
| Independent fair draws | at least 1,280 | 18 |
| Rounded weight updates | at least 1,280 | 18 |
| Pilot preference | 4,680 | 72 |

All delayed-source entries are lower bounds. The lower opportunity used for the weighted menu also holds for fair draws. The column on bit flips has matching upper bounds for these mechanisms. Each row uses the same first receiver. The filter-only and fair rows are comparison rules, with no claim of asymptotic optimality for them.

## What the pilot changes

All true pilot signs agree for X errors. Such errors can leave direct verification almost silent. The grouped identity code first checks seven signs on each group of 16, pooling nine candidates from each group that passes. Its first seven emitting groups suffice to fill a packet of 60. A nonzero word can also pass. The derivation counts this possibility before crediting a clean packet.

After a short report, the pilot variant uses the grouped identity for constant signs and the lag filter otherwise. Denote the per-frame direct target by $b_F$ and the number released in frame $t$ by $Y_t$. Stop this preference at the first cumulative positive shortfall $\sum_t (b_F-Y_t)_+\ge BKu$, summing only over preference frames. Activate the weighted menu with equal weights on the following frame. No source parameter or unmeasured error enters this rule. The regular menu still supplies all subsequent choices.

The proof in [Switching](../Switching.md) treats these extra frames as inactive. The per-frame shortfall from the unit cap is at most $1-b_F/B+(b_F-Y_t)_+/B$. Relative to the original cumulative allowance, the additional charge is at most $Ku+1$, including the last frame. This is $o(m)$, even if the preference never ends. Frame selection remains predictable and the risk bound per frame is unchanged. Neither the rate nor the leading memory coefficient changes. This is a choice of schedule within the streaming protocol. It does not impose the separate 32-qubit confirmed-delivery cap. In this example the filter uses a register of 20 pairs and the identity script uses 21 with groups of 16.

At both 32,768 and 100,000 inputs, even a zero report on every remaining frame cannot exhaust the preference budget. On successful nonconstant calibration all filter opportunities are therefore retained. At 100,000 inputs the [certificates](../data/delay_controls.csv) increase from 6,642 to 20,582 pairs with ideal gates and from 4,469 to 13,202 with herald probability 0.0001 per local entangler. Choosing the filter unconditionally after the same start gives those same delayed-source lower bounds.

## What cannot be preassigned

Suppose the two-arm schedule after the same start is drawn before the experiment, with arbitrary correlations between choices but independently of the source, measurements and circuit coins. To guarantee 4,680 pairs at 99% on the delay source it must allocate fewer than three grouped frames **in expectation** among the 31 later frames. A fixed grouped frame produces fewer than 1.93 pairs on average under this stationary law. This calculation uses the unconditional mean, dropping the nonconstant-pilot restriction only on nonnegative rewards.

On the X source the resulting probability of any joint success is below 0.932, and that for 72 pairs below 0.437. The latter bound charges every trajectory having any fast release, then uses the mean of the packet cap on the remaining grouped frames. The [two-source calculation](../code/ablation.py) and [outward endpoints](../data/separation.csv) implement the argument. The schedule must choose one of the same two circuits for each full post-switch frame. A different code, packet size or unrestricted LOCC scheme is outside this comparison.

## Varying the flip probability

The same settings work throughout the interval from 12% to 13.6% per pair. The pilot rule gives 72 pairs with joint success above 0.9928. A preassigned schedule retaining the 4,680-pair delay guarantee has joint success below 0.748 at 72 pairs throughout this interval. With the grouped circuit removed, any release has probability below 0.124. The sharp 18 and 72 thresholds in the table concern the 13.5% example.

For clean group probability $z$ and nonzero escape probability $h$, both the emission probability $a=h+(1-h)z$ and the conditional clean probability $z/a$ decrease as the flip probability grows. By binomial monotonicity the pilot lower bound is smallest at 13.6%. The direct or filtered first-hit bound and the mean grouped packet cap are largest at 12%. The interval follows by [rational endpoint checks](bit_interval.py) or [independent Wolfram calculation](../checks/bit_interval.wl). No parameter scan or tuning is involved.

## What weight updates contribute

Up to the first positive release both weights remain equal. For the bit source, the 99% threshold is exactly 18 for the original controller and for fair choices. Their expected outputs need not coincide. The [weight comparison](weights/comparison.md) bounds the increase in the mean number of pairs credited only on a complete pass between 0.0333 and 0.0366 per record. The [threshold calculation](weights/threshold.md) also bounds the small difference at 36 pairs. The large change at 99% comes from selecting the grouped circuit with the pilot.

[Short bounds](thresholds.py) prove that even a history-dependent choice of the two arms after an empty first frame cannot improve the overall 99% threshold beyond 72. The [independent derivation](group/README.md) works directly with the readout errors. It resolves the shared groups at packet boundaries and extends the upper bound to three fixed mechanisms over all 32 frames. The [exact frame law](group/exact_frame.csv) includes false releases. The extra calculations are rational probability checks and do not add Lean hypotheses or targets.

## Reproduce

From the repository root run the following with the packages listed in the main README.

~~~sh
python -B reproduce.py
python -B reproduce.py --paired --workers 4
python -B code/receiver.py --n 32768 --source bit --controller pilot
~~~

The first command checks the analytic tables, both derivations of the packet law and the transition to the weighted menu on a longer clock. The second also recomputes [all 48 histories](../data/paired_runs.csv). Add `--stim` to compare a full 32-frame pilot run with the independent stabilizer backend. The paired inputs are synthetic. Histories share a source and pilot seed within each comparison. They do not determine any probability bound. The [earlier delayed traces](../data/branches.csv) give the per-arm counts for the original three examples. The Wolfram Language files [arms](../checks/arms.wl), [thresholds](../checks/thresholds.wl) and [pilot](../checks/pilot.wl) check the main bounds independently.
