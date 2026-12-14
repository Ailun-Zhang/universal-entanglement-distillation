# Isolating the effect of the weight update

## Result

Take $N=32768$ fresh Bell pairs. Independently on each pair, apply $X$ on one side with probability $0.135$. The phase labels are zero. There are no gate faults. Each local projected bit is read nine times with independent error probability $0.01$ and a majority vote. Compare two receivers using the **same pilot, initial rule, switching threshold, two arms and packet verification**. One uses the upward-rounded weight update. The other draws each arm with probability $1/2$ on every menu frame. Only the choice law after switching differs.

Let $Y$ be the reported number of pairs, and put $Z=Y\mathbf 1_{\rm pass}$, where pass means that the complete reported list passes the joint ideal Bell test. Writing $A$ for adaptive and $U$ for uniform, we obtain
$$
 \boxed{\quad 0.0333<\mathbb E_A Z-\mathbb E_U Z<0.0366
              \quad\text{pairs per run}.\quad} \tag{1}
$$
The uniform receiver has $90.2340<\mathbb E_U Z<90.2452$. Thus the update's relative benefit here is about four parts in ten thousand. Comparing the complete receiver to a filter that never switches measures a different effect.

The result uses independent fresh coins. It compares expectations under the two policies, with no assertion that every adaptive realization wins. [weights.py](weights.py) checks the finite inequalities with exact rational arithmetic. [The threshold calculation](threshold.md) treats joint success at 36 pairs.

## 1. Clock and frame rewards

The receiver has 32 frames of $B=1024$ sites, packet length 60, group length 16 and two arms. The first 176 sites are a pilot, paid once. A constant pilot chooses direct processing, otherwise the pilot chooses a lag from 1 to 12 using the mismatch score. A report below $14(60-2\cdot20)=280$ first enables the menu on the **next** frame. Lag estimates remain fixed. Given any startup record, fresh frames have the same conditional arm laws under either policy by independence. No later startup record is used after switching.

Write $F$ for the lag filter and $G$ for the grouped identity script. The filter has at most eight packets of 20 reported pairs, the identity script at most nine packets of 18. Let $\mu_j$ be the mean report and $p_j^+$ the probability of a positive report on a single fresh frame of arm $j$. Uniformly in the pilot estimate,
$$
 \begin{array}{c|c|c|c}
 j&\mu_j&p_j^+&\Pr(\text{exactly one packet})\\\hline
 F&[0,0.027)&[0,0.00134)&<0.00134\\
 G&(5.790,5.793)&(0.318,0.322)&>0.314
 \end{array} \tag{2}
$$
The formulas giving (2) are below. Any startup packet has release probability at most $h=0.000167$. Only direct processing can fill all 14, and those checks use disjoint inputs and independent coins conditional on the pilot. The probability of failing to switch after the first frame is at most $h^{14}$.

## 2. Movement of the rounded weights

On an active frame let $p$ be the normalized weight of $G$, initially $1/2$, and $a=1/6+2p/3$ its draw probability. The update uses $D=BAu=73728$, with $A=12,u=6$. For a report $y$ it multiplies the selected weight by $1+y/(D a_j)$, where $a_G=a,\ a_F=1-a$. After dividing by the **old** total it multiplies both entries by $P=262144$ and rounds each upward to an integer.

Before rounding, the normalized increment of $p$ is $p(1-p)y/(Da+py)$ for $G$ and $-p(1-p)y/[D(1-a)+(1-p)y]$ for $F$. Consequently the conditional mean increment before rounding lies between
$$
 p(1-p)\left(\frac{\mu_G}{D+243}-\frac{\mu_F}{D}\right)
 \quad\text{and}\quad \frac{\mu_G}{4D} . \tag{3}
$$
Here $p/a\le3/2$ and $y\le162$. The selection probabilities cancel inside each conditional mean, with the realized reward of the selected arm alone.

The two upward rounding errors are in $[0,1)$. If $p'$ is the updated unrounded proportion, their effect on its normalized value has magnitude at most $\max(p',1-p')/P$ because the total before rounding is at least $P$. Also $p(1-p)/a\le3/5$ and $p(1-p)/(1-a)\le3/5$, by completing the square. Thus a single step moves $p$ by at most $0.6(162/D)+1/P$. There are at most 31 menu frames. Before a draw there have been at most 30 steps, so
$$
 0.46<p<0.54,\quad p(1-p)\ge0.2484,\quad
 \max(p',1-p')<0.542,\quad \max(a,1-a)<0.527.
$$

A zero report maps the integer weights to total $P$ or $P+1$. Either total is a fixed point under further zero reports, since $\lceil Pn/(P+1)\rceil=n$ for $1\le n\le P$. The initial equal weights also remain equal after zero reports. Accordingly a nonzero rounding displacement requires a positive report in the present or preceding frame. Each such event has probability at most $v=0.527(0.322)+0.00134$ by (2). **After averaging over the active history**, the rounding contribution per step has magnitude at most $e=2v(0.542)/P$. This last bound is conditional on the startup record, not on the most recent menu reward.

Using (2)–(3), the conditional-on-startup mean drift per step is between
$$
 l=0.2484\left(\frac{5.790}{D+243}-\frac{0.027}{D}\right)-e>0,
 \qquad u_*=\frac{5.793}{4D}+e .
$$
If $m'\le31$ menu frames remain, the adaptive advantage in mean report is $(\mu_G-\mu_F)\sum_{i=1}^{m'}\mathbb E(a_i-1/2)$. Summing the drift bounds from the equal start supplies the factor $(2/3)\binom{m'}2$. In particular delayed switching cannot give a negative conditional advantage. The shared startup reports cancel. The unconditional report gain therefore lies between
$$
 (1-h^{14})\,310\, l(5.790-0.027)
 \quad\text{and}\quad 310\,u_*\,5.793 .
$$
Both receivers have failure probability at most $N^{-2}=2^{-30}$. Since $0\le Y\le8960$, replacing the two reports by their all-pass versions enlarges this interval by at most $8960\,2^{-30}$ at each end. This proves (1).

## 3. Deriving the finite arm bounds

Let $e_9=\Pr[\operatorname{Bin}(9,0.01)\ge5]$, $\eta=2e_9(1-e_9)$, and $s=1-\eta$. One bilateral sign is wrong with probability $\eta$. An all-clean packet passes its $2q$ closing comparisons with probability $s^{2q}$. On a packet with a nonzero opening or data label, the probability of acceptance is at most $1/(4^q-1)$, including readout noise. Indeed the last erroneous data word clears the register only by matching one uniform nonzero Pauli. Later clean words act invertibly. A final independent Clifford spreads nonzero register mass uniformly, so every closing word, including one shifted by the independent read errors, has probability at most $1/(4^q-1)$. If only closing labels are nonzero, a match requires at least one specified parity error and has probability at most $\eta$. Such a packet cannot damage its delivered data. For $q=20,21$ every nonclean packet therefore has acceptance probability at most $\eta$. The separate joint-risk bound follows by summing the opening-or-data bound over the packet ceilings, $32\max(14/(4^{20}-1),34/(4^{21}-1))\le2^{-30}$.

The filter selects targets using only $X$-basis reference signs. These cannot reveal the independent $X$ errors on the targets. Conditional on that selection, a fully clean 60-pair packet thus has probability at most $0.865^{60}$. The same bound holds on the direct branch. The per-packet release upper bound is $h_*=0.865^{60}s^{40}+\eta<h$, proving the $F$ row.

The grouped identity script processes 64 independent groups of 16. Only the zero word can be tested at a depth less than 16, after seven checks. Accepted groups give nine candidates each. Set $z=0.865^{16}$. A nonzero group label becomes uniform over $4^{16}-1$ nonzero labels after the random Clifford. The probability of accepting a group and the conditional probability that $t$ specified remaining pairs are clean are respectively
$$
 a_* = z s^7 +(1-z)\frac{2^{25}-s^7}{4^{16}-1},\qquad
 C_t=\frac{z s^7 +(1-z)(2^7 4^{9-t}-s^7)/(4^{16}-1)}{a_*}.
$$
For the second count, sum over measured syndrome bits against their readout probabilities. The seven unobserved phase bits give $2^7$, the unconstrained retained pairs give $4^{9-t}$, and removing the excluded all-zero input subtracts $s^7$.

Let $K\sim\operatorname{Bin}(64,a_*)$. Conditional on $K$, the successful groups in order have independent labels with the conditional law just computed. The probabilities of an entirely clean and correctly read first or second packet are
$$
 T_1=\Pr(K\ge7)C_9^6 C_6 s^{42},\qquad
 T_2=\Pr(K\ge14)C_3^2 C_9^6 s^{42}.
$$
The second packet uses three labels from the end of group 7 and three from the start of group 14. These two packet events need not be independent. Every later packet needs $K\ge20$. Hence
$$
 18(T_1+T_2)\le\mu_G\le18(T_1+T_2)+126\Pr(K\ge20)+162\eta.
$$
Using $T_1\le p_G^+\le\mu_G/18$ and $\Pr(Y_G=18)\ge2T_1-\mu_G/18$ proves (2).

For the optional absolute uniform-mean interval in (1), an all-zero pilot occurs with probability $s^{176}$. It selects direct processing with inferred lag one. A lag-one frame whose 512 references are read correctly has 511 eligible targets and eight full packets. Put $c=0.865^{60}s^{40}$ and let $\mu_G^-,\mu_G^+$ denote the two preceding explicit bounds. Then
$$
 s^{176}\left[280c+31(1-h_*^{14})(\mu_G^-+160s^{512}c)/2\right]
       -8960\,2^{-30}
 \ \le\ \mathbb E_U Z
 \ \le\ \frac{280h_*}{1-h_*^{14}}
              +31(\mu_G^++160h_*)/2 .
$$
The geometric term covers any extra startup frames. All bounds use the finite receiver at this source. They imply no uniform advantage on unknown correlated inputs.
