# A coupling bound on this source

The positive gains in [the mean](comparison.md) and [the 36-pair threshold](threshold.md) are small. The same argument gives an upper bound on the statistical difference of delivered lists on the specified independent $X$-error source.

Couple the two policies to use identical initial choices, source frames and fresh verification randomness for any common action. Give them the same new uniform variate on each menu frame. The adaptive policy selects the identity script for a variate below $a_t$, the uniform policy for a variate below $1/2$. They have the correct respective marginal laws. Their startup and switch times agree exactly.

Use the notation of the mean proof. Taking the absolute size of the unrounded update *before* averaging, and using the same rounding contribution $e$, gives
$$
 \mathbb E |p_{t+1}-p_t|
 \ \le\ \frac{\mu_G+\mu_F}{4D}+e
 \ \le\ \frac{5.820}{4D}+e .
$$
The expectation here is conditional on the startup record, averaged over later menu histories. Since $p_1=1/2$ and $a_t=1/6+2p_t/3$, a triangle bound gives
$$
 \Pr(\text{at least one different menu draw})
 \le\sum_t\mathbb E |a_t-1/2|
 \le310\left(\frac{5.820}{4D}+e\right)
 <0.00634.
$$

On a frame with unequal actions, at least one policy must report a positive number of pairs for that frame's delivered list to differ. Given the past and those actions, the fresh frame is independent and the chance of at least one positive report is at most $0.322+0.00134$ by the union bound. If the two actions agree, the frame's outcome is identical under the coupling. No adaptive weights enter the physical action once chosen. Consequently
$$
 \Pr(\text{different delivered lists})
 \le 0.32334\,(310)\left(\frac{5.820}{4D}+e\right)
 <0.00205 .
$$
Here a delivered list means the sequence of reported pair counts and their resulting Bell labels, without the internal record of unused decisions. This upper-bounds the total variation distance between the two resulting list distributions and thus the absolute difference for every complete-list success threshold. The coupling is a mathematical comparison. The assertion concerns these distributions under a specified joint construction and need not hold if the two runs instead use independent random seeds.
