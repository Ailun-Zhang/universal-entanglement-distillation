# Ordered and shuffled records in the same delayed-reference Bell test

This is an **analytical model prediction** for a proposed measurement. It uses no experimental files. It is separate from the archived event-ready herald alignment control.

## Reproduce

Run with a standard Python 3.10+ interpreter from this directory.

~~~sh
python -B shuffled_bell.py
python -B test_shuffled.py
~~~

Default parameters are \(N=4096\), true delay \(L=8\), independent innovation probability \(p=1/50\), and per-pair measurement visibility \(v=19/20\). The script uses 38 significant decimal digits with directed rounding for the power bounds. Use, for example, `--n 1024 --visibility 1` or `--precision 54 --output results54` for other cases. All saved predictions in this folder use \(p=1/50\). Choose different output folders when changing the flip probability. The diagnostic mean CHSH values in JSON are numerical approximations. The power intervals are the certified quantities. The test script independently enumerates finite phase words and checks 236 direct probabilities for small lengths.

## Two treatments of one source

The binary phase label satisfies \(X_t=X_{t-L}\oplus E_t\) with fair independent starting bits and independent Bernoulli-\(p\) innovations. The corresponding Bell state is \((|00\rangle+(-1)^{X_t}|11\rangle)/\sqrt2\). The two treatments use the same model, settings, visibility, mask, record length and test threshold. One preserves emission time. The other first permutes the intact pairs by a single uniform random permutation, independent of the labels, and discards its seed. Both parties still agree on partners. An equivalent implementation in this model assigns a uniformly random acquisition order in advance of the measurements. Reordering an already measured file while preserving its original basis choices does not in general have this distribution.

Slots are numbered from zero. References occupy residues \(R=\{0,1,2,4,5,8,10\}\) modulo 15. For each candidate lag \(h=1,\ldots,14\), use all directed edges from a reference at \(i\) to a nonreference at \(i+h<N\). Their count is \(m_h\). For one fixed \(h\), the edges have no common endpoint. Edges from different lag tests can overlap.

The reference is measured in \(X\otimes X\), yielding the product sign \(r_i\). On the target, draw independent fair bits \(u,b\), measure \(Z\) or \(X\) on Alice and \((Z+(-1)^bX)/\sqrt2\) on Bob, with outcomes \(A_t,B_t\). A win requires
\[
 (-1)^{ub}r_i^{\,u}A_tB_t=1.
\]
Every recorded site contributes a sign. In the assumed model, an ideal pair product is multiplied by an independent sign of mean \(v\) on each emission. If each arm instead has independent no-click probability \(q\), each no-click is replaced by an independent fair sign, and each detected sign flips independently with probability \(e\), then \(v=(1-q)^2(1-2e)^2\). Thus \(v\) is a visibility for a **pair**, not a single-arm detection probability.

For fixed \(h\), let \(k_h\) be the smallest integer with
\[
 14\Pr\{\operatorname{Bin}(m_h,3/4)\ge k_h\}\le0.01 .
\]
The local bound uses fresh independent settings and no communication of current settings before outputs are fixed. The factor 14 is a union bound. The shuffled model is evaluated directly, with no assumption that every shuffled quantum source has a local hidden-variable description.

## Conditional power calculation

Given the phase labels, a fixed edge has win probability
\[
 w_0=\tfrac12+\frac{v+v^2}{4\sqrt2}
 \quad\text{for equal signs},\qquad
 w_1=\tfrac12+\frac{v-v^2}{4\sqrt2}
 \quad\text{for different signs}.
\]
The contribution from the \(Z\)-setting term contains one visibility factor, while the \(X\)-setting term uses two pairs. In particular \(w_1\) generally exceeds \(1/2\) for \(0<v<1\). On the ordered true lag, the endpoint differences are distinct innovations. The win count is exactly binomial with probability \((1-p)w_0+p w_1\).

Under a complete common shuffle, let \(W\) be the number of negative signs and let \(D\) count edges with different signs in the chosen lag test. Conditional on \(W=w\), all placements are uniform. If \(m=m_h\), there are \(N-2m\) unmatched sites, so
\[
 \Pr(D=d\mid W=w)=
 \frac{\binom md2^d}{\binom Nw}
 \sum_{j=0}^{m-d}\binom{m-d}j\binom{N-2m}{w-d-2j}.
\]
Out-of-range binomial coefficients are zero. Choose the disagreeing edges and orient them, then place two negative signs on \(j\) of the agreeing edges. The remaining negative signs occupy unmatched sites. Conditional on \(D=d\) the count of wins has the distribution of
\[
 \operatorname{Bin}(m-d,w_0)+\operatorname{Bin}(d,w_1)
\]
with independent terms. No independence between the original phase labels has been assumed for this calculation.

The lagged process decomposes into independent strands. For a strand of length \(b\) and \(p=A/B\), the probability generating polynomial of its count is
\[
 \frac{(1,z)\begin{pmatrix} B-A&Az\\ A&(B-A)z\end{pmatrix}^{b-1}(1,1)^{\rm T}}{2 B^{b-1}} .
\]
Multiply the \(L\) strand polynomials for the law of \(W\). The implementation uses the integer recursion within each strand. It then performs an outward-rounded convolution. Start with the per-word probabilities \(u_w=\Pr(W=w)/\binom Nw\). Apply the adjacent-sum rule \(u_i\leftarrow u_i+u_{i+1}\), to all remaining coordinates simultaneously, \(N-2m\) times. This sums over unmatched sites. Beginning at \(d=m\), read element \(d\), multiply by \(\binom md2^d\), then replace the vector by its sums two indices apart before reading \(d-1\). These two recursions implement the displayed combinatorial law using only nonnegative additions and products.

For the conditional tail, count failures up to \(m-k_h\). One recursion builds cumulative failure probabilities for \(m-d\) agreeing edges and one builds point probabilities for the \(d\) disagreeing edges. Their positive convolution avoids cancellation. Both win and loss probabilities are enclosed separately using rational brackets for \(\sqrt2\) computed by integer square root. All subsequent finite probability calculations are monotone functions of the nonnegative terms. Running with decimal floor and ceiling rounding in separate passes gives rigorous lower and upper bounds. Threshold selection itself uses integer sums.

## Main result

At \(N=4096\), the true lag has \(m_8=1091\) trials and \(k_8=864\) required wins. The ordered true-lag rejection probability is between 0.99395803038483 and 0.99395803038484. At the same tested lag the shuffled probability lies between \(7.36277249598\times10^{-15}\) and \(7.36277249600\times10^{-15}\). For the union over all tested lags the shuffled probability satisfies
\[
 8.0280\times10^{-15}
 \ \le\Pr\{\text{one or more lag tests reject after shuffling}\}
 \ \le 9.7607\times10^{-14}.
\]
The two endpoints come from the largest marginal rejection probability and the sum of the fourteen marginal probabilities. Full directed-rounding intervals are in the [per-lag table](results/comparison_N4096_L8_v19-20.csv) and [summary](results/comparison_N4096_L8_v19-20.json).

An independent mean check uses \(\rho=1-2p\). For strand lengths \(b_j\), the average product of two distinct uniformly drawn signs is
\[
 \bar c=\frac{2}{N(N-1)}\sum_{j=1}^L\sum_{k=1}^{b_j-1}(b_j-k)\rho^k .
\]
The mean score is \(\sqrt2(v+v^2\rho)=2.56877751\ldots\) on the ordered true lag and \(\sqrt2(v+v^2\bar c)=1.35773300\ldots\) after uniform shuffling. The mean alone would not establish the rejection probabilities above.

The familywise test addresses the Bell-local null. Its power in this phase model does not provide a confidence guarantee for identifying an unknown physical delay. No reported power is a probability of producing a distilled Bell pair. No claim is made about an apparatus with setting-dependent losses, correlations in the readout signs, or a permutation whose seed can be recovered.
