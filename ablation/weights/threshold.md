# Joint success at 36 pairs

Use the source and identical startup of [the finite mean comparison](comparison.md). Write $G_{36}=\Pr(Y\ge36,\ \text{complete list passes})$. With the same rounded adaptive and frozen uniform policies,
$$
 \boxed{\quad 0.000011<G_{36}^{A}-G_{36}^{U}<0.000013 .\quad}
$$
At the first positive report the two policies have identical raw hitting probabilities. Indeed all zero reports keep the initial choice law uniform. A joint pass condition can change that equality by at most $2^{-30}$. The 36-pair threshold is a simple point at which the policy can matter.

Every positive menu report is either one packet of 18 or 20 pairs or at least 36 pairs. An initial report of at least 36 already crosses the raw threshold. An initial report of 20 switches to the menu requiring only a first positive report, for which there is no policy difference. Thus only initial reports of zero contribute to the raw advantage. This event occurs with probability at least $1-14h$, $h=0.000167$, and leaves $M=31$ active frames.

Fix such a startup record. Let $v_j=\Pr(Y_j>0)$ and $w_j$ be the single-packet probability for arm $j=F,G$. The baseline zero probability is $z=1-(v_G+v_F)/2$, and $d=v_G-v_F>0$. A raw failure to reach 36 is either all zeros, identical for both policies, or exactly one positive report consisting of one packet. Before that packet the choices are uniform. The two possible single-packet histories change the probability of choosing $G$ by the following signed amounts, relative to $1/2$.

| First single packet | Immediately afterwards | After one or more further zeros |
|---|---:|---:|
| $G$, 18 pairs | $1/12291$ | $21/262145$ |
| $F$, 20 pairs | $-3/32777$ | $-71/786435$ |

These are exact fractions from the old-total upward rounding rule. Once a further zero has occurred, the total is $P$ or $P+1$, so zeros no longer change the weights. Put $a_-,a_+$ equal to the minimum and maximum in the first row, and $b_+$ equal to the larger magnitude in the second.

After the single packet there are $k$ frames left. If the two signed shifts in its row are $x_j,y_j$, the probability of all those future frames being zero is
$$
 W_j(k)=(z-dx_j)(z-dy_j)^{k-1}\quad(k\ge1),\qquad W_j(0)=1.
$$
The conditional raw advantage is exactly
$$
 \frac12\sum_{k=1}^{M-1} z^{M-1-k}
      \left[w_G(z^k-W_G(k))+w_F(z^k-W_F(k))\right]. \tag{1}
$$
This calculation never assumes access to a counterfactual reward. The prior zero path, the single-packet probability and the conditional future zero law determine each term.

From (2) in [the mean comparison](comparison.md), put
$$
 g_-=0.318,\quad g_+=0.322,\quad f_+=0.00134,\quad
 z_-=1-(g_++f_+)/2,\quad z_+=1-g_-/2,\quad
 d_-=g_--f_+,\quad d_+=g_+ .
$$
The difference of the two $k$-fold products in (1) telescopes into $k$ terms. For the $G$ row each term contains a positive difference at least $d_-a_-$ and $M-2$ other factors, including the prior zeros, each at least $z_--d_+a_+$. For the $F$ row the difference has magnitude at most $d_+ b_+$ and all other factors are at most $z_++d_+b_+$. Thus the unconditional raw gain is at least
$$
 (1-14h)\frac{\binom M2}{2}
 \left[0.314\,d_-a_-(z_--d_+a_+)^{M-2}
     -f_+ d_+ b_+(z_++d_+ b_+)^{M-2}\right].
$$
Dropping the negative $F$ terms gives the upper bound
$$
 \tfrac12\binom M2\,g_+d_+a_+ z_+^{M-2}.
$$
The raw interval is contained in $[0.000011037642,0.000012930978]$. Subtracting or adding $2^{-30}$ covers the respective all-pass comparison. [weights.py](weights.py) checks the rational endpoints and all four rounding fractions.
