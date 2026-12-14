# A single receiver with finite guarantees and asymptotic optimality

The qubit clock fixes both the frame length and the packet length. All logarithms are binary except ln. The experiments at a few horizons use the same scheduling rule. The safety statement covers arbitrary inputs. The throughput example uses a particular delayed phase model.

## Clock, packets and the first receiver

For $N\ge 2$ take $h=\lceil\log N\rceil$ and an integer $1\le g\le h$, tending to infinity at an arbitrarily slow rate. Set
$$
 W=4\lceil\sqrt h\rceil,\quad L=\max(56,W,hg),\quad
 B=\min(N,\max(1024,hL)),\quad m=\lfloor N/B\rfloor,\qquad
 K=J=2\lfloor h^{1/4}\rfloor .
$$
The numerical examples take $g=\lceil\sqrt h\rceil$. Discard an incomplete frame. If a selected receiver can propose at most $T$ complete packets in its frame, take
$$
 q(T)=\max\{2,\lceil\tfrac12\log(1+mT/\varepsilon)\rceil\}.
$$
Use the verifier in the Letter on each packet. If $L\le 2q(T)$ or no packet fits, that receiver aborts. An arbitrarily small horizon can just abort. Conditional on any prior record, the chance of any false release in that frame is bounded by $\varepsilon/m$. The decision of which receiver to run must precede its fresh verification randomness. Within an arm, proposed labels, length and packet boundaries may depend on its own data but never on the verification information. In particular a group that straddles a packet boundary is allowed. Its entire output can be regarded as determined before the checks. Deferred local Pauli dephasing of candidate pairs suffices for a conditional label analysis. Local flagged faults are accounted for by vetoes.

The first receiver measures the initial 176 signs once. Constant signs select direct delivery after removing that sign. Other records select the smaller minimizer of the mismatch count on positions 12 through 175 among the lags 1 through 12. The second rule uses alternating reference and target runs as in the Letter. It corrects a target only when its two flanking references agree, using at most eight lanes. These measurements cost the same prefix on the first frame. A later frame uses only its own sites for the flanking references. Use
$$
 T_F=\lfloor(B-176)/L\rfloor,\quad
 b_F=T_F(L-2q_F),\quad q_F=q(T_F).
$$
When $B\ge352$, the filter's number of packets is at most $\lfloor B/(2L)\rfloor\le T_F$. On the direct branch process at most $T_F L$ sites in each frame. For smaller B abort. The initial rule continues until the first frame releasing fewer than $b_F$ pairs. The weight comparison starts only in subsequent frames. On an ideal constant sign stream, the direct rule never switches and $b_F/B\to1$. All operations on this stream can be Clifford gates and Pauli measurements. With a noiseless apparatus the residual memory across any delivery cut on this input has flat Schmidt spectrum on every pure refined path. This is true even though the comparison menu allows fully general instruments.

## Costs for a fixed script

Even slots repeat the estimated-lag filter. Odd slots index the first $J/2$ fixed circuits. Require the input and output lengths, workspace and gate counts to be at most K. Reserve the first two general positions for the identity and a two-site circuit measuring the first X sign and correcting the second. Every fixed finite description eventually qualifies. The ordinary packet ceiling is $T_G=\lfloor KB/L\rfloor$, with $q_G=q(T_G)$. In the qubit library one may restrict to $k\le\ell$ by cropping. Rates below one can be supported by such scripts. In general dimensions and for adaptive channel ports use the comparison rule from the first frame, with no initial qubit test and no claim of a physical qubit memory bound for unbounded ports.

For $n=\lfloor B/\ell\rfloor$ calls returning k pairs each, group $a=\lfloor W/k\rfloor$ calls at a time. Discard an empty group. In a group of $l\le a$ calls with z nonzero Bell words, describe the zero word by one bit, and any nonzero word by a different leading bit followed by the l bad flags and $2kz$ literal bits. This is prefix free. For $s=\lceil\log L\rceil$, compare a random Clifford prefix of length $s+c$ for candidates of description length c. Ignore depths consuming the whole group and retain zero on no match. The first match rule returns at least $lk-s-c_{\rm true}$ pairs even if an earlier match was wrong. A nonzero difference escapes a depth-u comparison with probability at most $2^{-u}$, hence a false match in any one group occurs with probability at most $1/L$.

Only packets containing that group's candidate positions can be spoiled. The group occupies at most W consecutive positions, hence intersects at most two length-L packets. The release decision on other packets is independent of their position in the concatenation once their labels and the masks are fixed. Two spoiled packets cost at most $2L$ pairs. Consequently, with $G=\lceil n/a\rceil$, $c_j=nk/B$, single-call infidelity e and isolated mean release $\mu_j$,
$$
 c_j-\mu_j\le [n(1+2ke)+G(s+3)+L+2q_G nk/L]/B .
$$
Here the 3 includes one leading bit and the two-pair expectation bound. This argument needs no independence of errors within or between groups. For fixed k and $\ell$, $G/B=O(1/\sqrt h)$, $s=O(\log h)$, $q_G=O(h)$, $L/B=O(1/h)$ and $q_G/L=O(1/g)$. Thus the limiting loss is at most $(1+2ke)/\ell$. The last term is evaluated at the fixed witness, not at the growing output cap K. For a target rate below D choose a fixed high-overlap long code with a slightly larger rate, approximate it in the countable library and let its deficit tend to zero after the limit in N.

At $N=1024$, $L=56$, $W=16$, $s=6$, $K=J=2$, $T_F=15$, $q_F=12$, $T_G=36$ and $q_G=13$. The identity script on a perfect stream returns $16-1-6=9$ candidates per full group. No other candidate has its length, so even a tie is impossible. It proposes 576 pairs for ten packets and releases 300. This is a test of the ordinary arm in isolation. The receiver itself takes the faster path on this input, delivering 480. The two yields do not add.

## Feedback after a stopping time

Use the weights in the Letter with $\gamma=1/\lceil m^{1/4}\rceil$, $u=\max(2,\lceil\sqrt m\rceil)$ and $A=KJ/\gamma$. Let $I_t$ indicate that the comparison rule is active before frame t. The weights are frozen on the other frames. For a fixed generic script j, write $C_t=1_{\{j\text{ chosen}\}}/a_{tj}$ and $\widehat g_t=C_t r_t$ when active, zero otherwise. Here $r_t$ is actual released length divided by B. The quantity
$$
 V_t=1-I_t+I_t C_t
$$
has conditional mean one and conditional second moment at most $J/\gamma$. Since $D_t=I_t(c_j C_t-\widehat g_t)$ is nonnegative, $\mathbb E D_t\le c_j-\mu_j$. To see this, cancel the choice probability separately on each active history. Extending the nonnegative sum to the other histories can only increase it. The earlier nonselective channel leaves the stationary marginal of the current frame unchanged. No optional independence at the switch is assumed.

On the disabled frames the difference from $c_j$ is at most $(1-b_F/B)_+$ per frame except on the unique possible short report, which costs at most one more. The pathwise weight comparison on active frames therefore gives
$$
 \sum_t r_t\ge(1-\gamma)\big[c_j\sum_t V_t-\sum_t D_t-A(u\ln J+m/u)\big]
       -m(1-b_F/B)_+-1 .
$$
For $\delta>0$, the probability that the right side falls below its value with $\sum V_t=m(1-\delta)$ and $\sum D_t=m\delta$ is bounded by $J/(m\gamma\delta^2)+(c_j-\mu_j)/\delta$. The conclusion follows by the two limits above. The proof uses conditional means of the indicators but only an unconditional mean of the shortfall. The fixed-rate converse uses cropping and padding and the all-input risk. The qubit cap $c_j\le1$ is used only on the disabled frames.

Active storage is the largest register, one current group, and script or pilot work, $q_{\max}+O(\sqrt h)$ per side. The pending outputs of at most one packet, with no subsequent quantum access by the processor, occupy at most L further sites. If retained until acceptance the same protocol uses at most $L+q_{\max}+O(\sqrt h)$ qubits with no pending outputs elsewhere. For any prescribed total budget $\omega(\log N)$ choose g sufficiently slowly. Every fixed code is admitted, while the enumeration of a group needs at most $4^W$ trials. The rounded weight version uses the upward integer grid in the Letter. For a finite implementation set $P=(mJ)^3$ and replace each weight by $\lceil P p_{tj}(1+\widehat g_{tj}/(Au))\rceil$ after each active step. Upward rounding increases the normalizer by at most $J/P$ and adds at most $AumJ/P$ to the pathwise cost. At most $2P+J$ units of mass, hence logarithmic bit lengths, suffice. The finite examples below use this rounded rule.

## Finite guarantee from actual choices

In an active step write $p_t$ for the normalized weights and $w_t$ for their sum before normalization. The unrounded multiplier is $1+x_t$ with $x_t=p_t\cdot\widehat g_t/(Au)$. Since $(1-\gamma)x_t\le r_t/(Au)$ and each even weight retains its old numerator before division by the common normalization factor,
$$
 \Pr(\text{even slot}\mid\text{past})\ge
 \frac\gamma2+\frac{1-\gamma}{2}\prod_{i<t}(1+x_i+J/P)^{-1}
 \ \ge\ a_r=\frac12(1-r/(BAu)-mJ/P)_+
$$
while total reported length is below $r$. The second step applies the following product inequality with the rounding increment included in each term, $\prod_i(1+x_i)^{-1}\ge 1-\sum_i x_i$ for nonnegative x. This is a pathwise probability floor for either choice of weights, even if the other arms have positive realized rewards. They are never required to lose, and the unknown new output does not enter the choice.

Use delay $d=8$, reversal probability $p=1/50$. Exclude an incorrect pilot and the two constant words. Write $\delta_{\rm contest}$ for the lag contest error bound and $\delta_{\rm lag}=\delta_{\rm contest}+2^{1-d}(1-p)^{176-d}$ for the combined charge in Sec. S6. This single charge applies once at each tabulated length. At the true lag with correct classical readings, all targets depend only on the two adjacent fresh innovations. Conditional on an arbitrary past these are independent Bernoulli variables. Separate frames discard incomplete runs and use no crossing target. Use the number of targets in the first $B-176$ sites after paying the pilot in frame one, and B sites later. In each fresh frame thin its binomial accepted count into complete packets and count only packets with no wrong target and no gate flag. This gives the lower reward $Z_t$ in units of pairs described by the small-register formula in the Letter. A packet of L kept targets has clean probability $[(1-p)^2/((1-p)^2+p^2)]^L$ before multiplying by the gate survival bound. Separate flags at the two sites are independent. The flagged version of a general arm vetoes the rest of its frame after its first flag, since one group may feed two packets.

On the retained pilot event the first frame switches because the lag filter produces fewer packets than direct delivery. Couple the even-slot draw to a fresh uniform variable at each later frame. Until the total reaches r, the event of this variable being below $a_r$ forces a filter choice. Fresh innovations and masks give independent lower rewards even after revealing earlier output lengths. After crossing r extend the auxiliary variables arbitrarily with the same product law. Thus, with independent $I_t'\sim\mathrm{Ber}(a_r)$,
$$
 G_{\ge r}\ge[1-\delta_{\rm lag}]
 \Pr[Z_1+\sum_{t=2}^m I_t' Z_t\ge r]-\delta_{\rm read}-\varepsilon .
$$
This calculation first treats every physical readout as correct, then uses a coupling that subtracts the probability of any wrong majority. No trajectory is selected using future readout errors. Charging the all-input false-release bound covers errors in any other delivered packet. The proof does not require a uniform lower bound for general stationary sources. For any fixed N the class contains sources with delay at least N and therefore a separable N-site marginal despite rates close to one.

The exact integer clock and gate implementation are in the repository. Tables evaluated at the ten listed lengths are lower bounds, not optimized rates or a monotonicity claim between those lengths.

## A finite preference based on the pilot

The [two-source schedule](ablation/README.md) delays the first weighted draw. Charge its cumulative positive deficit, divided by B, against the inactive-frame budget. Only the deterministic bound on inactive shortfall changes, by at most Ku+1. Activation is still determined by past observations. The proof for active histories and the all-input risk allowance are the same.
