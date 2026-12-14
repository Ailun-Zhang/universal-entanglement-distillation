# Irrevocable delivery with a hard local buffer

The same policy, given only a memory cap \(C\), operates on 1024 emissions and considers every integer delay from 1 to 12. **Each laboratory has \(C\) coherent qubit positions in total, including the incoming qubit. No output leaves before acceptance.** Arbitrary classical memory, two-way messages, ideal logical one-qubit operations and repeatable local measurements are allowed. The source provides enough time between arrivals to finish the specified gates and exchanges. Continuous arrivals that must queue during the decision require a separate timing budget.

The source used to certify yield has fair initial signs and independent reversals of probability \(1/50\) at the true lag. The policy never takes that probability or the lag as input. Each already projected local bit has nine independent readings with flip probability \(1/100\), decided by majority. The flagged column assumes each local two-qubit gate independently fails with a herald of probability \(10^{-4}\). Any flag vetoes the current packet. The guarantee excludes undetected gate and storage errors, emission loss, and coherent readout ancillas.

| Total local qubits | Ideal gates, pairs | Worst joint success | Flagged gates, pairs | Worst joint success |
|---:|---:|---:|---:|---:|
| 20 | 63 | 0.9901443002038 | 57 | 0.9905925574237 |
| 22 | 82 | 0.9913212065297 | 73 | 0.9904880300596 |
| 32 | 169 | 0.9902408311553 | 134 | 0.9902809595408 |

The bounds hold simultaneously over the 12 possible true lags. In each column the smallest certified probability is at lag three. Success means reporting at least the stated number and passing the ideal Bell test on the **whole** delivery. On every input the probability of a positive report with any Bell error is at most \(1024^{-2}\). The table gives achievable lengths, with no assertion that these are optimal. [Per-lag results](hard_buffer.csv) record conservative rounding.

## Policy

Put \(q=12\), \(J=\min(16,\lfloor880/(C+35)\rfloor)\). A stage of \(m\) target positions at proposed delay \(d\) additionally uses \(g_d(m)=\max(d,\lceil m/3\rceil)\) reference positions. One packet has an opening stage of \(C-1\) targets and a closing stage of \(q\) targets. Let \(s_d\) be the resulting number of sites per packet and \(T_d=1024-Js_d\).

Measure the signs of the successive pilot pairs in \(X\). Each pair of competing lags \(d,h\) is compared just once, at prefix length \(\min(T_d,T_h)\). Prefer the smaller score \(d+4W_d\), breaking ties toward smaller lag, with \(W_d\) counting **all** lag-\(d\) differences in that prefix. Stop at the deadline of a candidate beating all others, or abort if none exists. Its final \(d\) observed signs supply the initial references. The constants and comparison times are fixed before the run.

Partition each stage into the \(d\) residue chains, distributing both the \(m+g\) sites and \(g\) intervals cyclically from the start of the stage. Within each chain split the sites as evenly as possible into its intervals, longer ones first. Each interval ends with a measured \(X\) reference. The last \(d\) positions are references. Intervals start just after the previous reference.

1. In the opening stage keep the interior targets in memory. Between unequal reference signs, measure the midpoint in \(X\) and continue in the half whose endpoint signs differ. Stop at adjacent positions. Correct the unmeasured signs to the left reference of their final interval. Let \(M\le C-1\) be the number left.
2. If \(M\le q\), no pairs are delivered from this packet. Otherwise draw the first \(q\) coordinates of a uniform binary symplectic transformation on these \(M\) pairs, implemented by bilateral conjugate Clifford gates. For each incoming closing target, immediately perform a local Bell measurement with one designated coordinate on each side, consuming both pairs. Only the classical outcome waits for the subsequent reference.
3. Require zero bit differences in the \(q\) Bell comparisons. Insert the measured phase differences between the observed reference signs. In each closing interval require at most one sign change. An interval of \(e\) steps admits one word for equal endpoints and \(e\) words for unequal endpoints. Let \(W\) be the product of these counts. Perform \(r=\lceil\log_2 W\rceil\) additional independent random Pauli sign checks on the remaining \(M-q\) positions, one pivot per check. A pivot uses \(X\) or \(Y\) equiprobably and each other live position uses one uniform Pauli, including identity. Bob uses complex conjugation throughout.
4. Abort that packet if a check fails, a gate flags or \(M\le q+r\). Otherwise deliver all \(M-q-r\) remaining pairs at once and clear the processor. No later quantum operation references those pairs. Maintain the final \(d\) classical references for the next packet.

## Safety and yield

Parity-only readout, discarding and the final Bell test have Bell-diagonal effects, and the bilateral Clifford operations permute the Bell basis up to phase. Inductively every decision probability and the joint error are unchanged by prior Bell dephasing. Fix any complete input label and comparison noise, independently of the fresh masks. All reference signs, the \(M\) opening labels, and \(W\) are then fixed for each packet. Flagged paths only remove releases.

If the opening label is zero the output cannot be wrong. Otherwise put \(k=M-q\). Among \(4^M-1\) uniformly transformed nonzero words, at most \(W(4^k-1)\) pass the main checks and have a nonzero residual. This remains true if noisy comparisons or bit errors shift the allowed set. Fresh extra checks suppress a still nonzero residual by at least \(2^{-r}\), even after independent sign noise of rate at most half. Thus
\[
 \Pr(\text{false release per packet})
 \le \frac{W(4^k-1)}{(4^M-1)2^r}\le4^{-q}.
\]
The subtraction of one counts only residuals that can cause an error. It permits \(J=16\) at the smallest cap. A union bound gives \(J4^{-q}\le1024^{-2}\).

For yield, subtract the probability of any wrong majority, at most \(2048\Pr[\mathrm{Bin}(9,.01)\ge5]\). With noiseless readout, a win against every rival guarantees stopping at the true deadline. The [deadline program](deadline_bounds.py) tracks the last \(\max(d,h)\) signs and the difference \(W_h-W_d\). Its fixed-point weights round down after each transition. It clips large positive margins down and drops large negative ones. Thus all credited wins are conservative. The per-comparison upper error bounds from [deadline_errors.csv](deadline_errors.csv) are added at each true lag.

After the true deadline, all subsequent internal increments are independent of the pilot, including in intervals sharing an endpoint. Credit only intervals with at most one reversal. In \(e\) steps the all-zero path has integer weight \(49^e\) and each single reversal has weight \(49^{e-1}\), over denominator \(50^e\). For an opening interval these paths keep \(e-1\) and \(e-1-\mathrm{depth}\) ideal targets, respectively, where depth is the number of midpoint measurements. For a closing interval they multiply \(W\) by 1 and \(e\), respectively. With these paths the proposed packet succeeds whenever no gate flags.

To extract one random symplectic coordinate from \(n\) positions, choose a uniform nonzero Pauli \(P\) and a uniform anticommuting partner \(Q\). Use a pivot inside the support of \(P\). Local basis changes and \(\mathrm{wt}(P)-1\) controlled gates reduce \(P\) to its one-site \(X\). Given \(P\), the transformed \(Q\) has independent uniform Pauli factors off the pivot. Eliminate each nonidentity factor with one controlled gate and local rotations. The mean cost per coordinate is at most \(3(n-1)/2\), using \(4^n-1\ge3n\). Recurse on the complementary positions without physically swapping wires. The uniform choice of each anticommuting pair and a hypothetical uniform completion on the complement give precisely the claimed marginal of the uniform symplectic action.

For paths producing \(y=k-r>0\), an upper bound on mean entanglers **per laboratory** is
\[
 g=q+\left\lceil\frac34\left[q(2M-q-1)+\frac{r(2k-r-1)}2\right]\right\rceil .
\]
This includes the local Bell comparisons. Multiply that mass by \((1-f)^{2g}\) for local herald probability \(f\), a lower bound by Jensen's inequality. The [integer code](hard_buffer_bounds.py) rounds this factor down on a \(2^{-80}\) grid, assigns uncredited mass to zero, and convolves the packet law \(J\) times. Multiply the tail by the true-lag pilot guarantee, subtract the majority bound and \(J4^{-q}\). The latter covers any incorrect delivery from an uncredited packet.

## Reproduction

Run the following commands from this directory. Python 3.12 and NumPy 2.x suffice for the tables. The fixed-slot test also needs Stim 1.16.0 and the included [device backend](../code/device.py).

```text
python -B deadline_bounds.py --out deadline_errors.csv
python -B hard_buffer_bounds.py --pilot deadline_errors.csv --out hard_buffer.csv
python -B test_blind_buffer.py --out buffer_replays.csv
```

The [fixed-slot test](test_blind_buffer.py) instantiates exactly two times the stated cap in the stabilizer backend. It admits one new pair at a time and recycles a slot only after destructive measurement, discard or unconditional release. It compares the instruction stream and all delivered stabilizers against an independent Bell-label simulation. [Replay results](buffer_replays.csv) use a fixed seed for diagnostic reproducibility, independent of the proof. A physical controller needs fresh random masks independent of the input.

For a secondary audit, [reverse_margin.py](reverse_margin.py) propagates the contest boundary backwards using a different history convention, upward rounding and an explicit binomial escape allowance. [Results](reverse_margin.csv) cover all 396 comparisons. [Wolfram Language](Buffer_check.wl) checks the packet law independently via balanced-tree depth counts, full enumeration of endpoint subsets and a 64-bit survival grid. [Output](Checks/Buffer_WL.txt) gives the same six thresholds. It uses the shared pilot table and does not replace the independent backwards check.

## Unknown reversal rate

[Uniform interval certificates](Interval.md) use the same circuits and fixed deadlines. The 32-position design yields at least 162 pairs with ideal gates and 123 with heralded faults across every lag from 1 to 12 and every reversal probability in [1/60, 1/45].
