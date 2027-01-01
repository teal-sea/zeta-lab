# The signed derivative calculation now reaches exponent 11/20

**Result for the unrotated arithmetic sum.** In the top range of conductors $q\asymp T^{3/5}$, the divisor terms through $d\le T^{11/20-\epsilon}$ can be discarded at a cost smaller than $T$ divided by any fixed power of $\log T$. This applies to the **full original coefficients**, including prime powers and products with repeated factors, with no restriction to the prime-pair experiment. It is an estimate on part of a particular arithmetic sum, not a proof of a larger simple-zero proportion.

The main step was to keep the arithmetic coefficients and oscillatory factors together, then combine two character polynomials **after** taking an absolute value. The resulting product is an ordinary Dirichlet convolution. This allows a wider range of factor sizes than our first calculation. It also exposes a term that does not change under further regrouping. Its size explains why this estimate stops at exponent 11/20.

## Exact statement and how the ranges join

Fix $0<\epsilon<1/20$ and $J>0$. Write $L=\log T$, $\ell=\log(T/(2\pi))$, $Y=T^{3/5}$, $X=YT$, $c=225/256$ and $I_q=(qT/(2\pi),qT/\pi]$. Let $b(n)=\mu(n)(1-5u/3)(1+u)$ for $n\le Y$, $u=\log(n)/L$, and zero otherwise. The coefficient from the two derivative moments is

$$A=-c\,\Lambda*\log*\log*b-\ell\,\Lambda*\log,$$

where $*$ denotes Dirichlet convolution and $\Lambda$ is the von Mangoldt function. Put $Z=T^{11/20-\epsilon}$. For squarefree $q=dr$ the centered divisor contribution is

$$S_{\le Z}^\circ=\sum_{\substack{Y/2<q=dr\le Y\\q\text{ squarefree},\ d\le Z}}\frac{b(q)}{q\varphi(r)}\sum_{\substack{m\in I_q\\(m,q)=1}} A(m)\left(\cos(2\pi m\bar r/d)-\frac{\mu(d)}{\varphi(d)}\right).$$

Here $\bar r$ is the inverse modulo $d$ and the bracket at $d=1$ is zero. Write $S_{\le Z}$ for the same sum with only the cosine. Then the working derivation gives

$$\boxed{|S_{\le Z}^\circ|+|S_{\le Z}|\ll_{J,\epsilon} T L^{-J}.}$$

This controls the absolute value **after summing**, not the sum of absolute values over individual triples. The constants can be ineffective. Here is the full join, with the original coefficient at both ends:

1. On $X/(4\pi)<m\le X/\pi$, $|A(m)|\ll L^3\tau_3(m)$, where $\tau_3$ counts ordered three-factor products. Indeed $\Lambda*\log\le(\log m)^2$ by $\sum_{a\mid m}\Lambda(a)=\log m$. Bound the other two factors in the longer convolution by the logarithm and the bounded taper. This array is independent of $q$.
2. Apply the [small-divisor theorem](../derivative-gain/small-divisors/README.md) to this **uncut** array through $Z_0=\sqrt Y/L^{J+20}$ for the cosine sum. For the centered sum the difference is negligible by the [uniform offset estimate](../derivative-gain/Centered-residual.md), for example with $\delta=1/2$. This uses the coprimality condition and both moving endpoints.
3. For sufficiently large $T$, $T^{29/100}<Z_0<Z$. Start the [full-coefficient proof](full-coefficients/README.md) at $Z_0$, keeping the last interval clipped at $Z$. Use saving exponent $J+1$ per block and sum $O(L)$ blocks. The proof covers both versions of the sum. There is no overlap or gap. Neither step uses an average over rotated inputs.

The contribution of all divisors equals the full primitive projection, since the $\varphi(d)$-weighted means $\mu(d)$ sum to zero. The unit means $\mu(d)/\varphi(d)$ do not. Consequently, up to $O_{J,\epsilon}(TL^{-J})$, the full top-conductor sum is just the **centered tail** with $d>Z$. The same statement holds with the uncentered tail. This is not a bound for that tail. The condition $d>Z$ forces $r<q/Z\le Y/Z=T^{1/20+\epsilon}$. The exact tail is $r<q/Z$; $r<Y/Z$ is not the converse. Every fixed $r$, including $r=1$, remains possible.

## Why the estimate works and where it stops

A character modulo $d$ has primitive conductor $f\mid d$. Work on a block $d\asymp D$, $f\asymp F$ and put $R=Y/D$. Separate the low-conductor modes before expanding $\Lambda$. For the high modes, the Heath-Brown identity replaces it by a bounded number of shorter factors. Long standalone smooth factors can be summed using the exact mean subtraction. Group the remaining factors into products of sizes $U,V$ with $T^{1/2}\ll U\ll T$, $V\gg T^{3/5}$ and $UV\asymp X$. The two coprimality conditions involving $r$ cost only powers of $L$ when their common multiple is retained. The [full proof, §§4-5](full-coefficients/README.md) treats the masks and sharp endpoints.

After normalization, the crucial large-sieve cost is bounded up to fixed powers of $L$ by

$$\sqrt{\frac1F+\frac{F}{UR}+\frac{F}{V}+\frac{F^3}{VUR}}.$$

Keeping this expression intact avoids the unnecessary requirement $F^2\le V$. The last term inside the root can be of order $D^4/(XY)$ when $F\asymp D$. Since $XY=T^{11/5}$ it becomes order one at $D=T^{11/20}$. At $D\asymp T^{3/5}$ its square root is of order $T^{1/10}$. Moving factors between $U$ and $V$ does not change $UV$. This rules out a saving from that **bound alone**, not from the arithmetic sum itself.

## What the experiment found

The numerical calculation concerns the [specified prime pairs](SCOPE.md), **not the full coefficient theorem**. Eight heights from 512 to 16,384 gave 5,832,526 eligible conductor/product pairs. The signed sum changed sign three times. At the largest height the normalized sum was $-1.0780\times10^{-5}$ and its magnitude was 1.092 times the exhaustive rotation RMS. Six of eight magnitudes were below one RMS. There is no inferred limiting rate. See [measurements.csv](measurements.csv) and [the controls](finite/README.md).

We also obtained an [average bound for a single common rotation](Rotation.md) across the entire prime-pair range, including the largest divisors. Its second moment agrees exactly with the independent-rotation control by orthogonality of primitive characters. The original multiplier is fixed at one. The average does not exclude it from the exceptional set.

## What remains

The most direct next test is $r=1$, hence $d=q$: bound the signed average of the coefficient at the original phase $\cos(2\pi m/q)-\mu(q)/\varphi(q)$ on $I_q$, without replacing the conductor sum by its absolute majorant. This is part of the actual residual, not an additional rotation experiment. Even control of the entire top range would not by itself extend the moment theorem or prove 75% simplicity: the other conductors and contour errors still have to be handled.

For the proof sequence see [the first regrouping](regroup/README.md), [the prime-pair power estimate](power-range/README.md) and [the full-coefficient argument](full-coefficients/README.md). The [experiments and provenance](Evidence.md) distinguish the analytic estimates, finite measurements and controls. These are working analytic proofs using classical inequalities. The exact checks exercise identities, endpoint conventions and loss budgets, not the analytic proof itself. No independent external analytic review or proof-kernel replay is claimed.
