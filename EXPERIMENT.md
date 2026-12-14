# Experimental protocol and resource accounting

## A measurement-only test

Fix a clock of 4096 emissions before taking the data. Number the slots from zero. The protocol uses no coherent delay lines or joint operations between emissions. It consumes the tested pairs. A distillation run requires a separate stream.

1. In residues 0, 1, 2, 4, 5, 8 and 10 modulo 15, measure X on each side.
2. In every other slot draw local, independent, uniform settings u and v. Alice measures Z for u=0 and X for u=1. Bob measures (Z+X)/√2 for v=0 and (Z−X)/√2 for v=1. Current settings must remain private until both outcomes are fixed.
3. Record +1 as 0 and −1 as 1. At a missing detection generate an independent fair outcome on the affected arm. Retain the predeclared clock and every trial. No event filtering or offset search is allowed beyond the specified 14 lags in this test.
4. For lag h from 1 to 14, use each reference with a test h slots later. If the earlier outputs are a,b and the test outputs are A,B, a win is A XOR B = u AND (v XOR a XOR b). Each lag uses disjoint edges. Different lags may share trials.

The CSV schema is `trial,u,v,a,b`, one row per slot. In a reference row leave both setting fields empty. In every row the last two fields are the outputs on that slot. The scorer expects that any missing outcome has already been assigned. Keep a separate record of losses and assignment randomness.

~~~sh
python -B code/bell_scan.py --export-demo example.csv
python -B code/bell_scan.py --record example.csv
~~~

The first command writes synthetic data to a new file. The second scores them. Under locality, conditional win probability is at most 3/4. The binomial upper tail at each lag is multiplied by 14 and capped at one. The 1% familywise test at lag eight requires 864 wins in 1091 trials. This threshold tests locality. A large score does not by itself identify the lag at a given confidence or certify an output rate.

For an ordered source with lag eight and reversal probability 0.02, the calculation in [chsh.csv](data/chsh.csv) uses independent pair contrast 0.95. With per-arm detection efficiency η and independent losses, random output assignment multiplies the pair contrast by η². At unit intrinsic contrast, achieving 0.95 therefore requires η ≥ √0.95. For the [matched control](controls/MatchedControl/README.md) the sign sequence is uniformly permuted before choosing any settings. A programmable source can do this to its preparation record. Permuting the results of a completed measurement with fixed roles changes the test.

## One receiver across horizons

The first 176 X-sign measurements select a code. If all signs agree, subtract that sign and verify directly. Otherwise estimate the lag and keep targets whose flanking references agree. A report below the direct yield on perfect input activates the comparison menu for all remaining frames. The learner observes only the number released. Fig. 2(c) uses the four consecutive frames from the first command below. The other runs use the same clock and storage rule. See the [derivation](Switching.md) and [finite certificates](data/menu.csv).

~~~sh
python -B code/receiver.py --n 4096
python -B code/receiver.py --n 100000 --flag 0.0001
python -B code/receiver.py --n 1024 --source plus --stim
~~~

The probability bounds for the switching receiver include the small chance of a constant pilot under delayed dephasing. The original fixed lag-only circuit is retained for sensitivity studies. It uses a slightly smaller calibration charge and never activates the menu.

For the [two-source comparison](ablation/README.md), add `--controller pilot` after `--n 32768` and choose `--source delay` or `--source bit`. The latter flips one member of each pair independently with probability 0.135. These trials keep the original pilot and packet masks. Only the post-trigger schedule changes. The comparison called `--controller filter` retains that same startup, including direct verification on a constant pilot.

## Delivery

The receiver selects a delay from 1 through 12. All speeds, reversal probabilities and injected errors are inputs to the simulator, never to the decision that ranks delays. Table I uses N=1024 and p=0.02. Unless varied, the actual delay is eight. A reported success of k pairs counts only if at least k are released and the entire positive report passes its joint ideal Bell test. The risk H is the joint probability of a positive report and a failed test, averaged over the protocol randomness.

| Receiver | Pilot | Stored per side | Additional sealed outputs per side | Local reads per projected bit | Guaranteed pairs with ideal gates | With independent heralds at 0.0001 per local entangler |
|---|---:|---:|---:|---:|---:|---:|
| [Register](code/rolling.py) | 176 | 20 | 32 | 9 | 160 | 96 |
| [Destructive](code/single.py) | 256 | 22 | 20 | 1 | 60 | 40 |

Both designs allow a traveling input measured immediately. Storage counts refer to addressable logical qubits. Link transmission, memory lifetime, controls, readout electronics and any error-correction overhead need separate budgets. At most eight targets wait one delay for their right reference. Each sealed output awaits its packet flag, beyond the reach of the processor. The next emission must allow enough time to complete required operations, measurements and classical exchange. The [confirmed receiver](confirmed/README.md) includes the arriving qubit in its cap. At 32 positions it guarantees 169 pairs with ideal gates and 134 under the stated heralds. These use the same nine-read measurement assumption. For comparison, the [independent batch circuit](code/streaming.py) uses 32 stored qubits plus an input and guarantees at least 45 pairs at every delay 1–12 in its ideal-gate model.

Nine reads mean independent 1% read errors on the same projected local bit. The single-read circuit instead accepts up to one discrepancy among 28 parity bits. Each comparison flips with probability 0.0198. Eight packets cost at most 8 × 29/(4¹⁴−1) in risk. The pilot compares disjoint triples separately for each pair of delay hypotheses. The [transfer calculation](code/single.py) accounts for shared noisy references along each residue chain. [A second calculation](checks/single_readout.wl) uses a polynomial whose power counts rejected targets plus 48 times the number accepted with an erroneous phase. It takes the pilot bound as input.

~~~sh
python -B code/test_circuits.py --trace single --seed 2503 --out single.json
python -B code/test_circuits.py --trace register --stim --out register.json
python -B code/test_circuits.py --trace mixed --stim --out mixed.json
~~~

The JSON includes gate instructions, measured parities and the slots that were released. A fixed seed illustrates a trajectory. The guarantees come from probability bounds. In the model a failed local entangling gate raises a flag, the whole packet is discarded and the fault cannot affect later packets. All unflagged logical gates, stored qubits and passive outputs are ideal. With independent silent faults of 0.0001 per local entangler, 244 of the 8192 simulated nine-read runs returned an erroneous positive report. See [the fault table](data/gate_faults.csv). No claim of fault tolerance for those errors follows from the flag calculation.

## Changing the output interface

After a silent, independent, uniformly distributed nonidentity two-qubit Pauli with probability 0.0001 per local entangler on both sides, the all-input risk cap implies a probability below 0.02547 of reporting even one pair and passing the whole test. This bound assumes product ancillary qubits, arbitrary single-qubit instruments, all interactions implemented through the noisy gates and no protected decoder on the reported physical outputs. It is a converse, independent of the Monte Carlo counts.

The [logical protocol](encoded/README.md) receives already encoded inputs. A controlled operation couples like columns in the two-level Golay blocks. Count encoding and final recovery separately. With a cap of 32 logical positions per side, this requires 32 × 529 = 16,928 physical positions per side and yields at least 161 logical pairs with the same silent gate rate, as assessed after ideal recovery. The [single-read variant](encoded/Extensions/README.md) adds a local veto based on syndrome likelihoods. No physical demonstration is claimed.

## Two bisection circuits

Run `python -B code/feedback_example.py` for a separate menu illustrating Sec. S6. Four frames with an additional 1% replacement by the maximally mixed state are distributed between a short-pilot phase decoder and a decoder that also corrects bit errors. The verifier uses 26 checks per frame to budget 4 × 2⁻²⁶ = 4096⁻². The scores are realized lengths. Both aborts and accepted lengths enter the update. The final Bell-label audit is never an input to the controller.

The independent [record alignment analysis](controls/HeraldAlignment/README.md) concerns an existing atom-based Bell experiment. It archives only derived summaries and the processing code. It tests sensitivity to mistiming a classical herald and makes no experimental claim for the delayed source or the receivers above.
