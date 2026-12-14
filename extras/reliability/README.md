# Two finite reliability extensions

Use the delayed model at N=1024, delay eight and p=1/50. The risk budget is ε=2⁻²⁰. With probability λ one arbitrary state replaces the entire input. The success target applies to the nominal input. These are analytic protocols using very large lists. The circuits of Table I are separate.

Run `python -B reproduce.py` from the repository root to check both tables by integer arithmetic. In the notation of Sec. S7 let $m=1016$, $C_i=\binom mi$, $V_i=\sum_{a\le i}C_a$, $q_i=p^i(1-p)^{m-i}$, $P_i=C_i q_i$ and $F_i=\sum_{a\le i}P_a$. Sort innovation words by increasing weight with a fixed tie rule. Write $v=2^{-m} S_p(\alpha)$. The separable comparison gives

$$
K_\lambda\le\left\lfloor\log_2\min\{1/v,1+\varepsilon/(\lambda v)\}\right\rfloor .
$$

Omit the second term when λ=0. In both constructions dephase in the Bell basis after extracting innovations and dropping the uniform prefix. A random symmetric binary matrix S implements the bilateral Clifford shear $(b,x)\mapsto (b,x+Sb)$ by phase gates and controlled Z. Discard S. A nonzero bit label then has uniform phase because a row, its matching column and the diagonal can realize any desired image. Phase-only inputs are unchanged. Read binary linear parities by reversible bilateral CNOT operations and X measurements, using at most one pair per independent row. A dependent row follows from earlier parities. Affine offsets are classical. The last rows can depend on the first answers.

## One adaptive parity at 99% success

[Integer certificate](adaptive_veto.py) and [bounds](adaptive_veto.csv). The exact optimum at λ=1/256 is 807. With λ=0 the construction gives at least 809, with an upper bound of 819. The simpler decoder in the paper reaches 807 on the nominal model.

For output k use two nested initial lists A and B of lengths L and M. For k=807 take all words up to weights 31 and 34. For k=809 take all words through weight 30 plus the first $\lfloor9C_{31}/10\rfloor$ of weight 31 in A. In B take all through 34 and the first $\lfloor C_{35}/16\rfloor$ of weight 35. Read a uniformly random matrix R of $d=m-k-1$ parity rows. Choose the first matching $e\in A$ or abort. Form the set of nonzero differences $e+z$ with $z\in B$ in the same bin. Abort on linear dependence. Otherwise read a uniformly chosen last parity evaluating to one on all the differences. Accept only if the answer agrees with e. This excludes every wrong candidate when the true phase belongs to B.

With $\rho=2^{-d}$, $\nu=M\rho$, $f=1_B/M$, put $p_j=\sqrt M\,\|f^{*j}\|_2$ and $Z=\sum_{j\ge2}\nu^j p_j/j!$. Convolution uses counting measure. A minimal relation of size $r\ge3$ has rank $r-1$ and occurs with probability $\rho^{r-1}$. Counting ordered tuples, then dividing by $r!$ and using Cauchy–Schwarz on the last convolution, bounds the probability of dependence for a fixed candidate by Z. The nominal success is at least

$$
P(A)-\rho\sum_{i=0}^{31}P_i V_i-Z.
$$

For a fixed true word x outside B the last bit is fair unless $x+e$ lies in the span. An odd representation forces rejection. For an even representation of size r, the specified independent differences lie in the kernel with probability $\rho^r$. A union bound adds at most $\sum_{r\ge2,\ r\ {\rm even}}\nu^r f^{*r}(x+e)/(2r!)$ to the baseline $\rho/2$ per candidate. The conditional tail law has maximum atom at most $1/M$ by direct comparison. Cauchy–Schwarz and $\nu\ge1$ give nominal risk at most $L\rho P(B^c)(1+Z)/2$. Averaging over A instead gives worst risk at most $L\rho(1+\sqrt{M/L} Z)/2+L/2^m$, where the final term covers the bit-error case. The script bounds the moments by counting tuples in a containing Hamming ball, using its Walsh transform and monotonicity under convolution.

## A sharper confidence threshold

[Integer certificate](high_confidence.py), [bounds](high_confidence.csv) and [independent calculation](High_confidence_check.wl). Here the success threshold itself is $\alpha=1-\varepsilon$, distinct from the 99% example. The exact values are

$$
 K_{2^{-j}}=735+j\quad(0\le j\le20),\qquad K_0=755.
$$

The converse above uses the fractional shell at weight 45. At this threshold the ordinary fixed-output optimum equals $K_0$, by cropping or padding and conversely always reporting a fixed output. Thus the full protection cost reaches the general ceiling of twenty checks.

For achievability let $L=3\cdot 2^{259}$ and take A to be the first L words. B contains all words through weight 45 and each word of weight 46 independently with probability 2/3. Use $d=m-k-4\ge257$ uniform affine rows. In the observed bin abort if B is affinely dependent. Assign the first 15 members of A in that bin, or all if fewer, distinct nonzero four-bit strings. Assign zero to every other member of B in the bin. Choose an affine map uniformly among those satisfying these assignments. Read the four bits. Accept and correct only a designated nonzero answer.

Write $g(x)=\Pr(x\in B)$, $M=\sum g(x)$ and $\nu=M2^{-d}<415$. For the unnormalized Walsh transform put $b_r=2^{-m}M^{1-r}\sum_u|\widehat g(u)|^r$. A minimal relation of r differences from a fixed true x gives at most $\nu^{r-1} b_r/r!$ by Fourier inversion and the same counting argument. Their sum ζ is below $10^{-11}$ by the moment bounds in the script. This also covers a tail word in the affine span. Otherwise the four-bit value at that word is uniform given the assignments. The nominal and worst risks are bounded by $(L2^{-d-4}+\zeta)(1-F_{45}-2P_{46}/3)$ and $L2^{-d-4}+\zeta+L2^{-m}$.

Finally write $T=2^{257}$ and $J=15$. Pairwise independent competitors have variance at most their mean. For weights through 44, Chebyshev bounds the probability of at least J earlier matches by $V_i T/(JT-V_i)^2$. For the last shell charge every excess candidate in a bin at the individual weight-45 probability. A bin count n of mean $\mu\le12$ satisfies $(n-J)_+\le(n-\mu)^2/[4(J-\mu)]$. Summing gives success at least

$$
 F_{44}+(L-V_{44})q_{45}
 -\sum_{i\le44}P_i\frac{V_i T}{(JT-V_i)^2}
 -\frac{q_{45}L}{4(J-12)}-\zeta .
$$

All comparisons to the thresholds are made before decimal display.
