# Independent extensions to the encoded receiver

These two calculations use the logical input and ideal recovery conventions of [the main certificate](../README.md). Both refer to the same \(N=1024\), unknown lag 1 through 12, \(p=1/50\), and local independent silent two-qubit faults with probability \(10^{-4}\). No change to the raw-pair claims is implied.

## One destructive physical read

A single optical or electronic read of each physical qubit is an additional noisy classical bit with error probability \(0.01\). It replaces all nine repeated readings. Use the same two levels of CSS Golay encoding. At logical measurements on the opening and closing checks only, let \(s\) denote the complete CSS syndrome of the corresponding *local* physical word. Write \(P_i(s)\) for its joint probability with total error parity \(i\). This distribution is computed at the true light-cone crossover of this wire. Set \(x=\min(P_0,P_1)\), \(y=\max(P_0,P_1)\). If \(x>\delta^2 y\), veto the entire packet. Otherwise use the MAP parity. Zero-probability syndromes can be assigned a veto. All pilot measurements, interval reference signs and search midpoints have no preceding entanglers. They use ordinary MAP decisions and are never vetoed. Thus no veto changes the calibration or any reference for a later packet. Recovery of a delivered pair is ordinary ideal recovery, not another veto.

For a two-level syndrome the proof in the main note gives
\(\sum_s\sqrt{P_0(s)P_1(s)}\le B(\theta)\).
On accepted syndromes \(x\le\delta\sqrt{xy}\). On vetoed syndromes \(x+y\le(\delta+1/\delta)\sqrt{xy}\). Write \(B_m\) for the readout-inclusive bound on the largest cone, \(B_o\) for the corresponding ideal output recovery bound and \(B_0\) for a bare measurement with 0.01 physical read error. Without conditioning on acceptance, the probability of an incorrect *trusted* measurement is bounded by \(\delta B_m\), and the probability of a veto by \(v=(\delta+1/\delta)B_m\). The first-error proof now allows the total risk
\[
 J\frac{4^{C-13}-1}{4^{C-1}-1}
 +4J(C-1)\max\{B_o,\delta B_m\}+2N B_0.
\]
This includes erroneous pilot and reference bits. It does not treat an untrusted bit as if it were corrected.

For yield one may fix the complete ideal trajectory with the veto tests evaluated but the vetoes temporarily ignored. Given this trajectory, the local physical error variables for gate-exposed wires are from disjoint packets. The controller uses only the prescribed references outside the packet. Each eligible packet, conditional even on its chosen gate masks, is retained with probability at least \(1-2(2q+r)v\) after the syndrome filter, by a union bound over its gate-exposed measured words. This lower factor is applied to the packet mass in addition to its public gate-budget survival probability. A first incorrect trusted measurement can still spoil the run and is charged by the global error term above. All operations in a vetoed packet can be completed virtually, with no release and with its remaining reference measurements still performed as scheduled.

| Logical cap | Physical qubits per side | \(\delta\) | Risk upper | Delivered pairs | Joint success lower |
|---:|---:|---:|---:|---:|---:|
| 20 | 10580 | \(1/5000\) | \(9.536651\times10^{-7}\) | 63 | .9901503306599 |
| 22 | 11638 | \(1/50\) | \(9.434815\times10^{-7}\) | 82 | .9913439937413 |
| 32 | 16928 | \(1/500\) | \(9.249875\times10^{-7}\) | 160 | .9906111325732 |

[Exact calculation](destructive.py) and [data](destructive.csv) use the same assumptions on ideal encoding, final local logical recovery and the gate-count cap as the main note. The interval on the measured wire's crossover is handled by optimal decoding at its actual parameter and the concavity of the posterior affinity. It is not assumed that one fixed mismatched decision rule is monotone.

## Smaller codes by an existence argument

Let \(n=2m+1\). Even-weight binary words of length \(n\) form a \(2m\)-dimensional nondegenerate symplectic space under dot product. Draw a uniform Lagrangian \(C_0\) of dimension \(m\), and use it for the X and Z CSS checks. This gives \(C_0^\perp=C_0\oplus\langle\mathbf1\rangle\) and one encoded qubit. Transversal controlled-NOT and Hadamard implement their logical versions. For phase gates it is enough that the code be self-orthogonal. The function \(c\mapsto |c|/2\bmod2\) is linear on \(C_0\). Choose a binary vector \(a\) with \(a\cdot c=|c|/2\bmod2\) on \(C_0\). Adding \(\mathbf1\) changes its parity without changing those constraints. Thus a fixed transversal \(Z^a\) corrects the stabilizer signs of \(S^{\otimes n}\) and its parity can fix the logical phase convention. This uses the same silent-fault model on two-qubit gates.

For a weight \(w<n/2\) physical error \(x\), nearest-error decoding fails only if some \(y\ne x\) of weight at most \(w\) shares its syndrome. For fixed \(x,y\), \(x+y\) cannot be the all-ones word since \(2w<n\). Its projection to the even subspace is nonzero and lies in the random Lagrangian with probability \(1/(2^m+1)\). The all-ones exception is why every \(2w\ge n\) case is explicitly charged as a failure. At physical crossover \(\theta\), the ensemble mean of the event that any competitor occurs is bounded by
\[
 U_n(\theta)=\sum_w\binom nw\theta^w(1-\theta)^{n-w}
 \begin{cases}
 \min\{1,(\sum_{i=0}^w\binom ni-1)/(2^m+1)\},&2w<n,\\
 1,&2w\ge n .
 \end{cases}
\]
For a given code, the competitor event is increasing in the set of actual bit flips. For each fixed nonzero syndrome-kernel vector \(z\), the condition \(|x+z|\le|x|\) is equivalent to \(|\mathrm{supp}(x)\cap\mathrm{supp}(z)|\ge |z|/2\). A code attaining no more than the ensemble average at the largest crossover therefore works for all smaller crossovers on all branches. In this argument the code is fixed **before** the input. There is no limit on how the logical state relates to the publicly known code.

The next lengths each meet
\(J(4^{C-13}-1)/(4^{C-1}-1)+4N U_n(\theta)\le 2^{-20}\).
This intentionally uses a coarser union count than in the explicit construction.

| Logical cap | Block length, nine reads | Total per side | Block length, one read | Total per side |
|---:|---:|---:|---:|---:|
| 20 | 253 | 5060 | 379 | 7580 |
| 22 | 223 | 4906 | 329 | 7238 |
| 32 | 263 | 8416 | 385 | 12320 |

[Integer check](random_code.py) gives sufficient lengths, with no assertion of minimality. This approach has no efficient code-selection or decoding guarantee. The explicit Golay circuit is preferable when an available decoder is required.

## Reproduction and diagnostic scope

In this layout run python -B destructive.py and python -B random_code.py from this directory. The common scripts are one directory above and use the neighbouring Finite directory for the original receiver. If assembling a separate archive with all application code in one directory, keep this Extensions directory directly underneath it. The independent single-read calculation reads deadline_errors.csv alongside the controller.

The [column simulator](column_replay.py) propagates independent local Pauli masks through the actual logical controller on a synthesized delayed Bell sequence. It draws each physical gate fault separately at probability \(10^{-4}\), then samples one of the 15 nonidentity two-wire Paulis. It generates a uniformly distributed physical computational word from each ideal measurement coset and applies the propagated mask and the specified independent physical readout noise. The decoder reconstructs the local comparison bit from the syndrome and the observed parity. It uses the actual backwards cone size for that wire. For speed, an exact mass bound often fixes the decision without an outer enumeration. When needed, it propagates upper and lower integer likelihoods through every outer candidate, falling back to exact products on any ambiguity. For nine readings the majority error is drawn from its exact binomial probability. A full replay is a classical Pauli-frame calculation, not an experimental measurement or a simulation of faults in the ideal encoding or recovery apparatus.

Run the following commands with the default seed 2503.

```text
python -B column_replay.py --cap 22 --copies 9
python -B column_replay.py --cap 32 --copies 1
```

| Diagnostic replay | Physical entanglers, both sides | Silent faults | Physical read errors after voting | Delivered | Residual wrong pairs |
|---|---:|---:|---:|---:|---:|
| [22 logical slots, nine reads](c22_nine.json) | 4073300 | 394 | 0 | 112 | 0 |
| [32 logical slots, one read](c32_single.json) | 6096196 | 570 | 8477 | 227 | 0 |

These two synthetic histories do not estimate a small failure probability. The proof uses the analytic bounds above. The hidden nominal reversal probability is used to generate the input for the replay but never given to the decision logic. The physical decoder uses the stipulated device fault and readout rates. For technical context see [Paetznick and Reichardt on the 23-qubit Golay code](https://arxiv.org/abs/1106.2190) and [Poulin on decoding concatenated blocks](https://arxiv.org/abs/quant-ph/0606126). This comparison does not supply a fault-tolerance threshold for a physical machine.
