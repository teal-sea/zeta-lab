# Remove the cancellation that costs nothing

The large opposite signs in the top and proper divisor columns of the [finite calculation](finite/README.md) motivate an exact decomposition. In this note $L_0=\log T$; other conventions are as in [the reduction](Reduction.md).

## Exact identity, at each conductor

For $q=dr>1$ squarefree define on units modulo $q$

$$J_{d,r}(m)=\varphi(d)\cos(2\pi m\bar r/d)-\mu(d),$$

with the first term equal to one for $d=1$. The sum of the cosine over the units modulo $d$ is the Ramanujan sum $\mu(d)$, since $r$ is invertible modulo $d$. Every such unit has $\varphi(r)$ unit lifts. Therefore $J_{d,r}$ has **zero mean over the unit residues of $q$**. Also $\sum_{d\mid q}\mu(d)=0$. Consequently the exact primitive projection on *every* integer, after taking the real part, is

$$\Re K_q(m)=1_{(m,q)=1}\sum_{dr=q}J_{d,r}(m).$$

In particular the $d=1$ term now vanishes. The original top term has mean $\mu(q)$ and the sum of the proper terms has mean $-\mu(q)$. The contribution of those two constant parts cancels for every individual unit $m$, for **any** coefficient array and at **any** height. This is not a statement that the centered terms cancel. The centering is on complete unit residues, not a fit to the measured windows. It uses no information about $A$.

## Why the centering is compatible with a cut

The zero sum of the means over all divisors does not by itself permit dropping them on a proper interval of divisors. We can bound the aggregate offset on that interval. Let $0<\delta<1$ be fixed and $Z\le Y^{1-\delta}$. For any $q$-independent array $F$ on the shell with $|F(m)|\ll L_0^3\tau_3(m)$, put

$$M_Z(F)=\sum_{Y/2<q\le Y}\frac{b(q)}{q\varphi(q)}\sum_{m\in I_q,(m,q)=1}F(m)\sum_{d\mid q,\ d\le Z}\mu(d).$$

Then for every fixed $B\ge0$,

$$M_Z(F)\ll_{B,\delta}T L_0^{-B}.$$

**Argument.** Write $q=dr$. The sign on squarefree support becomes $\mu(dr)\mu(d)=\mu(r)$. Fix $m,d$ with $d$ squarefree and $(m,d)=1$. Set $R=Y/d\ge Y^\delta$. The two moving endpoints impose just an interval in $r$ inside $(R/2,R]$: intersect with $[\pi m/(dT),2\pi m/(dT))$. The lower endpoint $\pi m/(dT)$ is the closed upper end of $I_q$, namely $m\le qT/\pi$. The upper endpoint $2\pi m/(dT)$ is the open lower end of $I_q$, namely $m>qT/(2\pi)$. The prefix bound below is uniform in the endpoints, so this correction does not change it. The remaining coprimality is $(r,md)=1$. With $P(q)$ the real taper multiplying $\mu(q)$, the remaining sum, aside from $1/(d\varphi(d))$, is

$$\sum_{r\text{ in interval},\ (r,md)=1}\mu(r)\frac{r}{\varphi(r)}\frac{P(dr)}{r^2}.$$

For every fixed $C$, the sum of $\mu(r)r/\varphi(r)$ over such an interval with this coprimality condition is $O_{C,\delta}(R L_0^{-C})$, uniformly in both endpoints. Here are the details. Expand $r/\varphi(r)=\sum_{j\mid r}\mu^2(j)/\varphi(j)$. The absolute contribution for $j>\sqrt R$ is at most $R\sum_{j>\sqrt R}1/(j\varphi(j))\ll R^{3/4}$. For smaller squarefree $j$ coprime to $md$, write $r=js$; the inner sum is of $\mu(s)$ with $(s,mdj)=1$ on a subinterval through $x=R/j\ge\sqrt R$. For polynomially bounded $g=mdj$, the prefix sums of $\mu(s)1_{(s,g)=1}$ through any endpoint $\le x$ are $O_{C,\delta}(xL_0^{-C})$. Indeed, expand this sequence as $\mu*1_{b\mid g^\infty}$, where the indicator means every prime of $b$ divides $g$. For $b\le\sqrt x$, use the prime number theorem for the Möbius sum with an arbitrary logarithmic saving, using the trivial bound for endpoints below $\sqrt{x/b}$. Summing costs at most $g/\varphi(g)\ll L_0$. For $b>\sqrt x$ the absolute cost is at most $x^{3/4}\prod_{p\mid g}(1-p^{-1/2})^{-1}\ll_\epsilon x^{3/4}g^\epsilon$, a power saving for sufficiently small $\epsilon$ depending on $\delta$. This proves the prefix estimate. Sum over $j$ by $\sum 1/(j\varphi(j))<\infty$.

The supremum plus total variation of $P(dr)/r^2$ on the interval is $O(R^{-2})$. Partial summation costs no extra endpoint factor, so the inner weighted sum is $O_{C,\delta}(L_0^{-C}/R)$. Now sum $1/(d\varphi(d)R)=1/(Y\varphi(d))$ over $d\le Z$ and use $\sum_{m\le X}|F(m)|\ll X L_0^5$. The result is $O_{C,\delta}(TL_0^{6-C})$. Taking $C=B+7$ suffices. This argument controls the constant offsets, **not** the oscillatory part on that larger divisor range.

## Combined consequence

Fix $B\ge0$, $Z=\sqrt Y/L_0^{B+20}$ and $V=T^{13/20}$. Let $A_V$ be the coefficient obtained by truncating the standalone logarithm factors at $V$. Put

$$H^\circ_{>Z}(m)=\sum_{Y/2<q\le Y}\frac{b(q)1_{m\in I_q}1_{(m,q)=1}}{q\varphi(q)}\sum_{dr=q,\ d>Z}J_{d,r}(m).$$

Combining the long-factor estimate, [the smaller-divisor elimination](small-divisors/README.md), and the offset estimate gives

$$\boxed{S=\sum_m A_V(m)H^\circ_{>Z}(m)+O_B(TL_0^{-B}).}$$

The cuts are applied in that order. The first discards representations in the coefficient and leaves a $q$-independent array; the second discards part of the projection for that array; the third changes the divisor means. No overlap is charged twice. Even conductors cancel in the full projection. A truncated projection need not vanish for an even conductor, so these $q$ are retained.

Since $|J_{d,r}|\le 2\varphi(d)$, the pointwise small-band kernel bound in [the norm calculation](Norm-obstruction.md) still works up to a factor of two. The centered residual keeps the same leading kernel energy and inherits the same obstruction to separate global estimates. The open question is cancellation of the signed pairing in the box. No estimate here forces its negative part below $o(TL^3)$.