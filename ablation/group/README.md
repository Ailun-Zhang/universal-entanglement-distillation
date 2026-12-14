# A fixed receiver on independent bit flips

This is an analytic comparison between the existing mechanisms. Take $N=32768$ independent input pairs in
$$
 \rho=\frac{173}{200}\Phi^+ + \frac{27}{200}\Psi^+ .
$$
The probability $0.135$ is the effective bit error of a **pair**. Applying independent flips at both laboratories at this rate would give a different source. The signs in $X$ all agree before detector noise. Logical gates and storage are ideal. Each projected local bit is read nine times with independent error probability $0.01$ per read. All random choices are fresh and independent of the source. The results are finite probability bounds, not estimates from chosen seeds.

At this horizon the default clock uses 32 frames of 1024 sites, packets of length 60, two menu slots and exploration probability $1/3$. The direct mechanism D has a cap of 14 packets. The lag mechanism L has at most 511 eligible positions and hence eight complete packets. D and L use a register of 20 pairs. The identity script G uses groups of 16 and a register of 21. It can propose at most nine complete packets. A packet releases either zero or 20 pairs on D and L, and zero or 18 on G. The initial receiver switches to the menu permanently after a frame below 280.

| Policy | What is certified |
|---|---|
| D and L only, keeping the initial switching rule | Probability of reporting anything below 0.042646 |
| Any assignment of D and L over all 32 frames | Probability of reporting anything below 0.071813 |
| Original feedback rule | At least 18 pairs and the entire delivery correct with probability above 0.99558285. The probability of even reporting 19 is below 0.969730. |
| Observed all-plus pilot and an initial direct report below 280, then G for 31 frames | At least 72 correct with probability above 0.99623013. The probability of reporting 73 is below 0.988730. |
| G for all 32 frames | At least 72 correct with probability above 0.99719111. The probability of reporting 90 is below 0.989547. |
| Any assignment of D, L and G over all 32 frames | Probability of reporting 73 below 0.989550 |

An assignment in the last row may randomize and use previous frame reports, but each frame's mechanism must be chosen before inspecting its fresh pairs. The initial pilot may still choose between D and L using sign comparisons. The comparison keeps the specified packet sizes and caps. The last row and the all-G construction together certify an optimum threshold of 72 at 99% among these assignments. The original rule has threshold exactly 18. This is a separation between the mechanisms and a quantified cost of the original assignment policy on this source. It does not claim that the learner outperforms a source-informed assignment, or give a converse for arbitrary LOCC.

## Direct and lag tests

Write $s=173/200$, $e=\Pr[\mathrm{Bin}(9,.01)\ge5]$, $\nu=2e(1-e)$ and $\Delta_q=(4^q-1)^{-1}$. The bit labels are independent of every sign-only reference result. Conditional on all the reference records, the bit labels at selected targets remain independent with clean probability $s$. Phase corrections can add a sign error but cannot remove a bit error.

For any D or L packet with a nonzero label in the register or data, the chance of release is at most $\Delta_{20}$, even with the independent comparison slips on closing labels. If the register and data are clean, the 20 closing bit labels still have to match their comparison noise. A bit matches with probability $s(1-\nu)+(1-s)\nu\le s$. Dropping all conditions on the closing phases only increases this probability. Thus a packet reports positively with probability at most
$$
 a=s^{60}+\Delta_{20}.
$$
This reasoning also covers a wrong closing label whose noise happens to make the comparison pass. The probability of **any** report is at most $1-(1-a)^b$, with $b=32\cdot14$ even for arbitrary assignment. With the initial trigger, on every no-report path there are at most $14+31\cdot8$ packets because the first zero enables the menu. These bounds require no assumption that the noisy pilot always succeeds.

## A short first-packet proof

At 16 one-pair tiles, the all-zero description is tested after seven Z comparisons. The depth of a nonzero description is at least 25, so only the zero description can emit. An emitting group leaves nine pairs. Let $u=s^{16}$, $A=(1-\nu)^7$. The probability of emission with any specified $h$ of these nine labels ideal is exactly
$$
 P_h=uA+(1-u)\frac{2^{25-2h}-A}{2^{32}-1}.
$$
Indeed any fixed nonzero input error becomes a uniform nonzero label under the group Clifford. Averaging the seven noisy comparisons over the full label cube gives $2^{25-2h}$ successful labels in expectation. Remove the zero word, of acceptance probability $A$. In particular $P_0=0.10527810773935\ldots$, and $P_9/P_0=0.93308174496725\ldots$. Counting every emitting group as clean would be incorrect.

The number $M$ of emitting groups is $\mathrm{Bin}(64,P_0)$. Conditional on their count and order, emitted blocks have independent conditional laws. The first packet uses six whole groups and six positions of the seventh. It is clean and passes its 42 closing comparisons with probability
$$
 V=\Pr(M\ge7)(P_9/P_0)^6(P_6/P_0)(1-\nu)^{42}
   =0.31829496940648\ldots .
$$
Until the first positive report both menu weights remain equal, including with the specified upward rounding. An initial zero enables 31 choices with a half chance of G at each such history. Any positive report is at least 18. Subtracting the original receiver's all-input risk $H\le32\max(14\Delta_{20},34\Delta_{21})$ gives
$$
 G_{\ge18}\ge1-(1-V/2)^{31}-32\max(14\Delta_{20},34\Delta_{21})
          >0.99536217 .
$$
The all-input error bound is independent of group-decoding success.

For a short converse put $T=\Pr(M\ge14)$. A G frame reports 18 with probability at least $V-T$, and reports anything with probability at most $V+T+\nu+\Delta_{21}$. To see the latter, without a second packet a positive report outside the credited event must pass with a nonzero main label or with a nonzero closing word canceled by a specific noise word. After a unique 18 report every menu selection probability remains below .501 until the next hit. In fact the post-hit weights are $(131072,131136)$, becoming $(131041,131104)$ after a zero and then staying fixed. Thus with $a_b=1-(1-a)^b$,
$$
 z=1-.501\,[V+T+\nu+\Delta_{21}+a_8],\qquad
 \Pr(Y\le18)\ge (1-a_{14})\left[z^{31}+\frac{31}{2}(V-T)z^{30}\right].
$$
This counts only the all-zero path and the 31 disjoint possibilities for a single G hit of 18 after an empty initial frame. It already implies $\Pr(Y\ge19)<0.972939$.

## Exact inclusion-exclusion with overlapping groups

A conditional emitted nine-pair word has the mixture
$$
 \omega\,\delta_0+(1-\omega)U_{18},\qquad
 \omega=\frac{A[u-(1-u)/(2^{32}-1)]}{P_0},
$$
where $U_{18}$ is uniform over 18 binary Pauli coordinates. The representation is exact, including the zero word inside the uniform component. Consider a subset $S$ of the nine possible packets, numbered from one. Let $n_g$ and $c_g$ count the selected positions and selected closing positions in emitted group $g$. The following are two useful credits.

* The all-clean credit requires all 60 labels to be ideal and every closing comparison to be unflipped. Its factor from group $g$ is $[\omega+(1-\omega)4^{-n_g}]\,(1-\nu)^{2c_g}$.
* The closer-adjusted credit requires an ideal initial register and ideal intervening data. It accepts the closing labels if they actually match the independent comparison errors. Its factor is $\omega(1-\nu)^{2c_g}+(1-\omega)4^{-n_g}$. It credits only correct output.

Multiply the appropriate factors over groups and by $\Pr(M\ge\lceil60\max S/9\rceil)$. The empty-set value is one. This gives the simultaneous credit probability $p_S$. For either credit convention the probability of exactly $j$ credited packets is
$$
 \sum_{t=j}^9(-1)^{t-j}\binom tj\sum_{|S|=t}p_S.
$$
A nine-pair group may feed two packets. The product runs over **groups**, so this dependence is retained exactly. [The one-frame table](credited_frame.csv) gives both laws. The chance of any actual release outside the second credit is at most $9\Delta_{21}$ per G frame. This also bounds the difference between its credited and actual count laws in total variation.

## Repeated choices and upper envelope

For the tightened online bounds, let $b$ be the probability of any G release and $c$ the probability of exactly one. The closer-adjusted law bounds each to within $9\Delta_{21}$. Write $d_0,l_0$ for the first and later fast probabilities of a positive report. Upper bounds are $a_{14},a_8$. Conditional on an all-correct pilot, conservative lower bounds are $1-(1-s^{60}(1-\nu)^{40})^{14}$ and $(1-\nu)^{512}[1-(1-s^{60}(1-\nu)^{40})^8]$, since the pilot selects lag one. The pilot event has probability $(1-\nu)^{176}$. Outside this event use zero for the fast lower bounds. The zero-report path has probability
$(1-d_0)[1-(b+l_0)/2]^{31}$
at fixed calibration. To add the single 18 histories use the exact two weight ratios following the hit, multiplying the respective no-hit probabilities as in the program. The proof does not condition the risk inequality on a rare favorable history.

For 31 fixed G frames convolve independent copies of the credited law. Subtract the chance of any uncredited release for a joint lower bound. Conditional on the all-plus pilot and an initial direct report below 280, that initial report is positive with probability at most $a_{14}/(1-a_{14})$ and wrong with probability at most $14\Delta_{20}/(1-a_{14})$. Add or subtract those charges where appropriate. In particular a total of at least 73 needs either some initial delivery or five later packets.

For arbitrary assignments, at each integer threshold from 1 through 73 take the larger of the G credited upper tail plus $9\Delta_{21}$ and the fast upper tail from $20\mathrm{Bin}(14,a)$. These nonincreasing bounds define one dominating variable capped at 73. Conditional on any previous history every new frame reward, capped the same way, is stochastically dominated. A sequential quantile coupling therefore bounds total yield by convolution of independent copies of the envelope. The pointwise maximum matters around thresholds 19 and 73. [The summary table](script_arm.csv) gives the resulting outward bounds.

## Run

The standalone [Python program](script_arm.py) uses only the standard library. Run python -B script_arm.py --out data to save both CSV tables. Within a frame the program uses integer common denominators for all 512 joint terms. Between independent frames it floors individual masses at $2^{-100}$, accounts for all missing mass, and rounds the envelope tails upward at $2^{-112}$. The displayed conclusions are checked as rational inequalities before formatting.

Run python -B test_script_arm.py for a second derivation. Exactly 20 emitting groups fill three packets. Only groups 7 and 14 cross their boundaries. The [independent check](test_script_arm.py) conditions on the ideal or uniform mixture component in each of those two groups, multiplies the three conditionally independent packet generating functions and averages the four cases. It convolves these triplets and any final partial triplet, then averages the binomial number of emitting groups. The test agrees exactly, as rational numbers, on all ten packet probabilities under each of the two credit conventions. It uses no inclusion-exclusion in the independent calculation.

## Optional exact one-frame quantum law

[exact_frame.py](exact_frame.py) resolves the small gap between credits and actual reports without using simulator labels. Run python -B exact_frame.py --out data. Its [table](exact_frame.csv) contains outward decimal endpoints for the exact probabilities of $j$ reports and the exact probabilities of $j$ reports **with the entire frame correct**. A report here means one released packet. Empty output passes.

Condition on the independent mixture bits of all emitted groups. Within a packet let $a,b,c$ count positions drawn from the uniform component in the 21 register, 18 data and 21 closing positions. Given these bits, each slot is either ideal or independently uniform. Define
$$
 M=4^{21},\quad t=\frac{M-4}{4(M-1)},\quad
 w=4^{-a},\quad v=M^{-1}+(w-M^{-1})t^b,\quad
 R=4^{-c}(1-\nu)^{2(21-c)}.
$$
Here $w,v$ are the probabilities of a zero register at initialization and just before the final Clifford, and $R$ is the probability that the noisy closing word equals zero.

For a zero data label the register update preserves whether the register is zero. For uniform data the probability of a zero next register is $1/4$ if currently zero, and $3/[4(M-1)]$ otherwise by the last-error cancellation rule. This affine update fixes $1/M$ and has slope $t$, proving the formula for $v$.

For the good-output event there are two disjoint paths. From a zero register the data must all be ideal to leave every output ideal, contributing $w4^{-b}$. From a nonzero register, a good data output cannot coincide with a cancellation to zero, since cancellation requires the initial label to commute with both controlled strings and the data label to be nonzero. For any fixed nonzero register and a random ordered isotropic Pauli pair, the two symplectic products are both zero with probability $(M/4-1)/(M-1)=t$, and any specified other two-bit pattern occurs with probability $M/[4(M-1)]$. Thus a good output has probability $t$ for a zero datum and $1/4$ for a uniform datum. These counts follow by symplectic invariance and the rank of the two independent symplectic functionals.

The final Clifford uniformly scrambles every nonzero register state. The conditional report probability and the probability of a correct report are consequently
$$
 p=vR+(1-v)\frac{1-R}{M-1},\qquad
 g=w4^{-b}R+(1-w)t^{18-b}4^{-b}\frac{1-R}{M-1}.
$$
All terms are products of powers in $a,b,c$. Average over groups wholly inside each packet and condition on the two shared mixture bits per three-packet block. Multiply the polynomials $1-p+pz$ for raw counts, or $1-p+gz$ for the joint all-correct law. Average over the number of emitted groups as above. The exact failure probability of one G frame is less than $2.378\times10^{-14}$. The program also checks that every reported-count tail is within the conservative credit allowance used by the main script.
