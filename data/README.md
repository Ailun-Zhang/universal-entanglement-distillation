# Tables

The CSV files use an ASCII header, commas, decimal points and no implicit index. Pair counts and ranks refer to the output of the whole protocol.

## correlations.csv

One row per ordered pair of emission times `s,t`, both indexed from one. The two final columns contain the expectation of the product of the two bilateral Pauli X observables. For independent signs this is the identity matrix. For delay eight it is zero unless the separation is divisible by eight. At separation 8k the value is 0.96 raised to the power k.

## lengths.csv

The example uses delay 8, reversal probability 1/50, target 99/100 and a risk cap of 1/N². The 160 tabulated sizes run from 16 to 16,384. Straight segments on the left of Fig. S1 join the tabulated rates. Markers and the inset use only powers of two.

| Field | Meaning |
|:---|:---|
| N | Number of input pairs |
| innovations | Number of independent reversals that could occur, N minus 8 |
| converse_w | First binomial shell reaching the target |
| achievable_w | First shell reaching the target divided by one minus the risk cap |
| achievable | Length of the unknown-parameter construction guaranteed by nested likelihood lists |
| upper | Upper bound on the parameter-informed optimum at the same risk |
| gap | Difference between upper and achievable |
| known_achievable | Lower bound using a list at the informed design point |
| type_bound | Optional whole-shell baseline, omitted from the plot |

A zero lower bound claims no positive guaranteed yield. The two shell indices only locate the fractional last shell. The main bound uses a fractional rank, which improves on taking a whole shell. The optional baseline assigns the reciprocal of the product of d(d+1), the number of initial d-bit words, the number of possible weights and the binomial multiplicity of the observed weight. At N=1024 its guarantee is 783.

## minimax.csv

The reversal probability varies over the full interval [1/50, 1/5] and the receiver knows the delay of 8. The target and the risk are the same as on the left of Fig. S1. The two integer bounds agree on each row.

- `method` specifies the certification of the minimum ratio of the two fractional ranks. `c_low_times_1e8` stores a lower bound multiplied by 100,000,000 and rounded down. The loss calculation uses the common rational bound 23/25.
- `v0,v1` are the first and last integers in the range swept by the real-valued informed lower bound. `k0,k1` enclose every informed optimum.
- `lower,upper` are the integer bounds on the minimax number of lost pairs at the specified N. The proof is uniform over the probability interval.
- `demand,cost` show the arguments of the two logarithms rounded to eight decimal places for readability. The integer decisions use the exact fractions.

The upper dashed curve on the right of Fig. S1 is the leading logarithm for all possible delays. It does not represent a finite-length certification for that growing class.

## selection.csv

The columns `J2,J4,J8` are the unweighted exponential moments in the stored-block example extended to m blocks and J alternatives. Integer m is fixed in every row. Conditioning independent Poisson counts on their sum evaluates the corresponding multinomial law. The code checks an upper bound of 1e-30 for the absolute contribution of omitted probabilities before floating point roundoff. Values are printed to ten decimal places. The reproduction test allows an absolute difference of 2e-9 in this file.

## The switching receiver

[menu.csv](menu.csv) gives ten horizons under each of two gate models. Each entry specifies the frame count, sites used per frame, packet length, register widths in the first and general receivers, menu size and local flag probability. The clean target is for a constant-sign stream with ideal gates. The remaining yield columns are for lag eight and reversal probability 0.02. Step counts pairs per packet. The product of step and good_packets is the guaranteed target. The even-slot probability column is a lower bound before hitting that target. A blank indicates that there is no active draw or no constant-stream certificate in that row. Pilot_upper includes both constant words as well as possible failure to learn the delay. G_lower charges every wrong readout majority and the full risk budget.

[trajectories.csv](trajectories.csv) is simulated data. The four consecutive rows with case equal to trigger are used in Fig. 2(c). The first frame has choice −1, the compulsory initial receiver. On later frames even slots use the lag filter. Odd slots use the compiled circuit. Fast_probability is measured before the draw and is one for the compulsory frame. The script_only example forces the identity circuit to check its behavior in isolation. It is not added to the direct yield. The diagnostic bad column never enters the choice of a code.

The [confirmed receiver](../confirmed/README.md) and the [encoded comparison](../encoded/README.md) have separate data directories. These results count the input port and all positions awaiting a decision.

## Receiver and order tables

All circuit examples in this directory are calculations or synthetic trials. The two independent controls have their own data dictionaries. A lower bound G counts a report of at least the specified number of pairs and a pass on the entire report. H counts any positive report failing the ideal joint test.

| File | Contents and units |
|---|---|
| [chsh.csv](chsh.csv) | For each true lag, visibility and record length, counts of comparisons and required wins, the single-lag null upper tail and the detection power rounded down. The significance budget is 0.01/14 per lag. |
| [power.csv](power.csv) | Smooth curves versus visibility for lag eight. Calculated with floating-point binomial sums for drawing, with absolute comparison tolerance 2e-8. Use chsh.csv for the bounds. |
| [erasure.csv](erasure.csv) | Negative-sign counts and their probabilities under the delayed and independent sources. Shuffling preserves the count but randomizes positions. |
| [erase_upper.csv](erase_upper.csv) | Upper bounds on delivering one or more good pairs after order erasure, obtained with a fractional likelihood-ratio test of size 1024⁻² or 1/2. |
| [delivery.csv](delivery.csv) | Stored-input circuits. d denotes true delay. Data is the slot count before phase correction. The six intervening probability columns are error charges. G_lower is rounded down. The blind design covers all twelve delays. Other rows use the shorter pilot at eight. |
| [small_buffer.csv](small_buffer.csv) | A different batch design with no sealed outputs. The storage column excludes one immediately measured input. Worst_gates is a per-laboratory upper count. Zero target is no positive certificate. |
| [packets.csv](packets.csv) | Nine reads per projected bit. Acceptance opportunities, active and pending qubits per side, target yield, mean local entangling gate upper bound per packet and the terms of the success calculation. |
| [single_pilot.csv](single_pilot.csv) | The eleven rival comparisons at true delay eight. Their error upper bounds can be added without assuming independence. |
| [single.csv](single.csv) | One destructive read per qubit. Pass_lower includes the permitted comparison error and absence of a gate flag. Conditional_lower applies after correct delay selection. |
| [feedback.csv](feedback.csv) | Probabilities before and after each frame of the alternate two-code example in Sec. S6, chosen decoder, number released and number of terminal checks. The last column is a simulator diagnostic. |
| [circuit_traces.csv](circuit_traces.csv) | One simulation per design. Counts for measurements, readout bits and entanglers are per side. The bad column counts incorrect pairs among the outputs. The example lengths are individual draws. |
| [gate_faults.csv](gate_faults.csv) | Six ensembles of 8192 runs each. G160_count and G96_count are joint successes. H_count and empty_count count erroneous positive and empty reports. Total_reported and two_qubit_local_total are sums. Limits are approximate 95% Wilson intervals per ensemble, used only for the simulation. |
| [contamination.csv](contamination.csv) | Whole-record replacement probability lambda at a fixed 99% success threshold. The nominal, worst and mixture risk bounds refer to the indicated decoder. The upper column is a converse. For the two lambda=0 rows the values achieved are lower bounds. See [additional results](../extras/reliability/README.md). |

The generator compares exact CSV fields, apart from the tolerances explicitly given for selection.csv and power.csv. Full fault counts use a separate opt-in run. The finite decision bounds use integer or rational calculations with outward rounding. Decimal entries for plotting do not control the decisions.

## Comparing circuit choices

See the [derivation and scope](../ablation/README.md). All four tables describe synthetic sources.

* [branches.csv](branches.csv) groups the three delayed-source histories in trajectories.csv by circuit. Frame and pair counts refer to actual reported histories.
* [delay_controls.csv](delay_controls.csv) compares the menu lower bound with repeated filtering after the same startup. With correct nonconstant calibration, pilot preference follows the filter at these horizons. The budget is in pairs. The last column is the evaluated lower-bound expression for one more packet, rounded upward. It is not an upper bound on achievable performance.
* [separation.csv](separation.csv) gives outward endpoints at 32,768 inputs. Empty cells indicate one-sided bounds. The row for 0.136 changes only the bit error rate for the 72-pair lower bound. The fixed-schedule rows assume a 99% guarantee of 4,680 on the delayed source.
* [paired_runs.csv](paired_runs.csv) has two sources, six matched input seeds and four controllers. The policy seed controls menu draws. The pilot lag is fitted even on a constant pilot. Direct, lag and script columns separate circuit use and released pairs. The bad count is for diagnosis only.
