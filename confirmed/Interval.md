## A continuous range of reversal probabilities

The controller in blind_buffer.py remains unchanged. Its nominal success guarantee also extends uniformly to a continuous range of \(p\). All of the following guarantees hold for **every** \(1\le d\le12\) and **every** \(p\) in the respective interval. The risk guarantee holds for all input states.

| Parameter interval | Total 20 | Total 22 | Total 32 |
|---|---:|---:|---:|
| \([1/60,1/45]\) | 59 / 53 | 78 / 69 | 162 / 123 |
| \([1/60,1/40]\) | 54 / 49 | 73 / 64 | 153 / 122 |

Entries give the ideal and heralded-fault results in that order. See [interval_results.csv](interval_results.csv). The two applications split at \(p=1/50\) and take the smaller of the guarantees on the resulting closed subintervals. Splitting changes only the proof.

For one such subinterval \([a,b]\), a fixed true lag and deadline \(T\), all rival comparisons can be evaluated from the same first \(T\) signs, even when an earlier deadline would have stopped the actual protocol. The sum \(E(p)\) of the error probabilities is a nonnegative weighted sum of \(p^w(1-p)^{T-d-w}\), over all initial signs, innovations and rivals. Let \(p\) interpolate geometrically in the odds \(p/(1-p)\) with parameter \(u\in[0,1]\). By Hölder,
\[
 E(p)\le \frac{E(a)^{1-u}E(b)^u}
 {(a^{1-u}b^u+(1-a)^{1-u}(1-b)^u)^{T-d}}
 \le \frac{\max(E(a),E(b))}
 {[1-(b-a)^2/(4a(1-b))]^{T-d}} .
\]
For the second bound, replace each geometric mean by its weighted harmonic mean. The sum of the two gaps from their weighted arithmetic means is \(u(1-u)(b-a)^2/[c(1-c)]\) with \(c=(1-u)b+ua\). This is a bound over the continuum, independent of numerical sampling.

Couple the packet innovations at \(p\) and \(b\) by thresholding one uniform random variable per edge. In the paths credited at \(b\), removing flips never introduces a second flip in any interval. It can only increase the number \(M\) of opening pairs kept and decrease the closing ambiguity and check count \(r\). For the lower gate-survival bound substitute \(C-1\) for \(M\) and the value of \(r\) at \(b\) into the monotone gate bound. This makes the credited packet law at \(b\) a lower law for every \(p\) considered. A positive credited output count can only increase. The argument uses the true-lag event determined by the correct pilot prefix. Conditional on that event the packet innovations are fresh. The readout and all-input risk terms are charged as in the single-point proof.

[interval_bounds.py](interval_bounds.py) uses [deadline_bounds.py](deadline_bounds.py) and the auxiliary pilot tables at \(p=1/60,1/45,1/40\). Run python -B interval_bounds.py --refresh to recompute the auxiliary tables. Use --data and --out to redirect the tables and CSV output when needed. Regeneration of the main table and all three auxiliary tables gave byte-identical results.