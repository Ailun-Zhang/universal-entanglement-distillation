# A finite positive comparison with silent entangling-gate faults

This comparison changes the interface. Every incoming half is already ideally encoded, and the output figure of merit is the overlap **after ideal local recovery** on the reported blocks. The all-input guarantee ranges over arbitrary joint logical states, including states entangled across emissions. It does not guarantee a bare physical Bell pair at the output port. Each local two-qubit gate has independent probability \(f=10^{-4}\) of a uniform nonidentity two-qubit Pauli immediately after the gate. Single-qubit operations and memory are ideal. Each measured physical bit is read nine times after projection with independent flip probability .01 and decided by majority. The following are exact lower or upper certificates with outward rounding. Yield is evaluated at \(N=1024,p=1/50\) for the same receiver at all true lags 1 through 12.

| Logical cap \(C\) | Physical qubits per side | Gate budget per packet per side \(G\) | Risk upper | Pairs at 99% | Worst joint success lower |
|---:|---:|---:|---:|---:|---:|
| 20 | 10580 | 333, automatic | \(9.536350\times10^{-7}\) | 63 | .9901692558780 |
| 22 | 11638 | 396, automatic | \(8.948742\times10^{-7}\) | 82 | .9913461613601 |
| 32 | 16928 | 500, enforced | \(9.079747\times10^{-7}\) | 161 | .9902004072802 |

**Code and circuit.** Concatenate the doubly even CSS Golay code twice. The even subcode \(C_0\) of the binary \([23,12,7]\) Golay code is self-orthogonal and \(C_0^\perp=C_0\cup(\mathbf1+C_0)\). The coset determines the logical bit by total parity. This gives a \([[23,1,7]]\) code with transversal \(H,S\) (up to inversion) and controlled-NOT. Use single-qubit rotations around each logical controlled-NOT to implement all controlled Paulis. A logical entangler costs 529 physical entanglers per side, coupling identical column indices, with no intermediate quantum correction. A measurement rotates the chosen logical axis to \(Z\), measures each column and uses the binary decoder below. No syndrome ancillas are assumed inside the receiver. Encoding, recovery, and the physical operations needed to furnish those interfaces are excluded from the stated processing width.

**Propagation and adaptation.** Couple each physical history to the ideal encoded circuit with the same classical random choices and ideal projector outcomes. Until the first incorrect decoded bit, commuting Pauli errors through a fixed ideal branch flips measurement results or produces a residual output Pauli, without changing any future control except through those bits. On each measured axis or output \(X,Z\) error component, propagate the single-column observable backwards through that side's actual Clifford prefix. Let \(g\le G\) count the entanglers where its support is nontrivial. The corresponding physical column bits are independent Bernoulli with
\[
 \theta(g,e)=[1-(1-16f/15)^g(1-2e)]/2,
\]
since exactly eight of the 15 errors anticommute. Here \(e=\Pr[\mathrm{Bin}(9,.01)\ge5]\) on measured wires and zero on outputs. The decoder uses the **actual** \(g,e\). A gate acts on the same column in different blocks, so their errors can be correlated. No independence between different decoded bits is used. The probability estimate is taken on the ideal path before restricting faults to successful decoding. Earlier agreement is dropped in the union bound at the first error.

**Soft binary decoding.** For one inner block write \(P_\theta(s,i)\) for the joint probability of the error syndrome \(s\) and its parity \(i\). Retain the whole likelihood pair for each inner syndrome. On the outer code sum the products of these 23 pairs over the 4096 parity words satisfying its syndrome, choosing the more probable total parity. For
\[
 Z=2\sum_s\sqrt{P_\theta(s,0)P_\theta(s,1)},\qquad
 B(\theta)=\tfrac12(253Z^7+1288Z^{11}+506Z^{15}+Z^{23}),
\]
the binary error probability is at most \(B(\theta)\). Indeed bound the smaller of the two outer masses by their geometric mean, expand into pairwise terms, and group opposite parities by their difference in \(\mathbf1+C_0\). Each weight-\(w\) difference contributes \(Z^w/2\), and the four coefficients are the enumerated odd-coset multiplicities. For a larger crossover below \(1/2\), independent extra flips translate syndromes and parities at random. The optimum error and \(Z\) cannot decrease, by concavity and translation invariance. This justifies evaluating the bound at the largest crossover without assuming a mismatched decoder behaves monotonically.

**Total risk and yield.** In a packet opened with \(M\) survivors, at most \(2q+r\) affected pairs are measured and \(M-q-r\) are reported. Here \(q=12\) and \(r\) counts extra tests. Each measured pair needs one binary decision on each side, and each reported pair needs at most two per side. This gives at most \(4M\) decisions per packet. Pilot and time references encounter no entanglers, including anchors shared by packets. On \(J\) packets an upper bound on additional error is
\[
 \eta=4J(C-1)B(\theta(G,e))+2N B(e).
\]
The ideal risk is at most \(J(4^{C-1-q}-1)/(4^{C-1}-1)\) by retaining the nonzero residual factor in the ideal coordinate test. Adding \(\eta\) gives the risk column above, always below \(2^{-20}\). In particular the strict factor for \(C=20\) matters. The extra branch veto at \(C=32\) can only remove ideal releases. The proof never samples a Clifford conditional on low cost. To bound yield, credit the same clean paths as in the unencoded packet certificate, weight each by the probability of staying within budget and subtract the entire risk above. Noise-free anchor measurements in this comparison refer to the ideal trajectory. Their actual decoding errors have already been charged in \(\eta\), so no second readout penalty is needed.

For \(k=M-q\), the gate-count generating polynomial on a credited path, normalized by its value at one, is
\[
 (1+3x)^{q(2M-q-1)/2+r(2k-r-1)/2}
 \prod_{n=M-q+1}^M[(1+3x)^n-1].
\]
At dimension \(n\), elimination uses the weight of a uniform nonzero Pauli minus one and an independent \(\mathrm{Bin}(n-1,3/4)\) number of additional entanglers. The \(q\) closing gates cancel the subtractions. The other factor also counts the ordinary supplemental tests. Sum the coefficients through \(G\). A packet about to exceed \(G\) is irrevocably vetoed and its unprocessed targets discarded. Read the remaining scheduled time references directly and keep their outcomes for later packets. No output from a vetoed packet can condition the choice or correction of any later packet. This schedule and the bound on first discrepancies remain valid for all adaptive trajectories.

[Exact code and decoder](golay_soft.py) · [Gate-distribution and probability certificate](encoded_table.py) · [Full numerical table](encoded.csv)

## Reproduction

Run the following from this directory. The scripts read the pilot table in [confirmed](../confirmed/README.md).

~~~sh
python -B test_golay_soft.py
python -B encoded_table.py
python -B Extensions/destructive.py
~~~

[Additional variants](Extensions/README.md) include a single destructive read per physical bit and a separate existence bound that does not promise efficient decoding.
