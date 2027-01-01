# What the rotation control actually proves

The identity and RMS bound in this note are for the prime-pair sum only.

The control in [the finite runs](finite/README.md) chooses one unit multiplier per conductor. There is a stronger interpretation. **Its reported full variance is exactly the variance for a single common multiplier across all conductors.** More precisely, the two mathematical variances agree. The reported numbers approximate them in binary64. No assertion about equality of higher moments is needed.

## Common rotation, exact identity

Use [the stated prime support and top dyad](SCOPE.md), and take **all** divisors of each conductor. Define $a_m=-\ell\log p\log s$ on the eligible products $m=ps$ before the $q$-dependent window and unit mask, zero elsewhere, with $\ell=\log(T/(2\pi))$. The smaller-prime range and $s>T^{13/20}$ specify a unique factorization. For $\chi$ modulo $q$, set $A_q(\chi)=\sum_{m\in I_q}a_m\chi(m)$, where the characters vanish on nonunits. At a unit $u$ let $Z_q(u)$ denote the full contribution with $m$ replaced by $um$ in the phase only. The means subtracted from the divisor terms sum to zero. The [primitive projection](../derivative-gain/Reduction.md), with the conjugated Gauss sum and the real part taken, gives

$$ Z_q(u)=\frac{b(q)}{q\varphi(q)}\sum_{\chi\bmod q\text{ primitive, even}}\tau(\bar\chi) A_q(\chi)\chi(u). $$

Conjugating and pairing characters retains precisely the even ones. All $q>1$, so there is no principal character. Let $M$ be the least common multiple of the participating $q$, and draw **one** uniform unit $U$ modulo $M$. Its reduction is uniform modulo each $q$. Two distinct primitive characters, including those from different conductors, have distinct lifts to the units modulo $M$ by uniqueness of the inducing primitive character. Thus all terms in the displayed expansions are orthogonal as functions of $U$. In particular $E Z_q=0$, different conductors have zero covariance, and $|\tau(\bar\chi)|^2=q$ gives

$$\boxed{E_U\left|\sum_q Z_q(U)\right|^2=\sum_q E_{u\bmod q}|Z_q(u)|^2=\sum_q\frac{|b(q)|^2}{q\varphi(q)^2}\sum_{\chi\bmod q\text{ primitive, even}}|A_q(\chi)|^2.}$$

The middle expression is the variance used by the independent control. This proof neither enumerates the large common group nor assumes independent residues. The identity concerns the full projection. A selected divisor band can reintroduce characters induced from smaller conductors: do not infer equality of the two variances for individual bands.

**Finite control.** The [paired-conductor cross-check](rotation-cross-check.json) uses the stored rotation vectors. For a pair of conductors $q,h$ put $g=\gcd(q,h)$. Under the common rotation, condition on the unit residue modulo $g$; the compatible lifts modulo $q$ and $h$ are then independent by the Chinese remainder theorem. Average the products of these conditional means and subtract the product of means. Across 2,997 noncoprime pairs at eight heights, the maximum absolute full covariance was below $1.1\cdot10^{-28}$ in binary64. For the large-divisor bin alone, the covariance at $T=16384$, $q=170,h=255$ was $-9.47757$. This checks the distinction between the complete and truncated projections.

## Size of the common-rotation average

Write $L=\log T$, $Y=T^{3/5}$ and $X=YT$. The common support of $a_m$ is in $(X/(4\pi),X/\pi]$. Its squared norm is $O(XL^5)$: at fixed $p$ there are $O(X/(pL))$ possible primes $s$ by Chebyshev, and $\sum_{T^{3/10}<p\le T^{1/2}}1/p=O(1)$ by partial summation. The coefficient is $O(L^3)$.

For each $q$, write $F_q(v)=\sum_{m\in I_q} a_m e(mv/q)$. Gauss inversion at a primitive character and Parseval on the unit group give

$$\sum_{\chi\bmod q\text{ primitive, even}}|A_q(\chi)|^2\le\frac{\varphi(q)}q\sum_{(v,q)=1}|F_q(v)|^2,$$

where $v$ runs over residues. In this step the additive sum has no coprimality mask on $m$; primitive Gauss inversion already supplies it. Bound each $F_q$ by the maximum over subintervals of the common support. The [maximal sampling estimate](transition/README.md) applies to any coefficients, not only primes, and gives a total $O((X+Y^2)XL^5)=O(X^2L^5)$ over these reduced fractions. Finally $|b(q)|\ll L^{-1}$ and $q/\varphi(q)\ll\log\log(3q)$. Hence

$$\operatorname{RMS}_U\left(\sum_q Z_q(U)\right)\ll \frac{T}{\sqrt{Y}}L^{3/2}\sqrt{\log\log(3Y)}.$$

Relative to $TL^3$ the scale is at most $O(T^{-3/10} L^{-3/2}\sqrt{\log\log(3Y)})$. In particular the fraction of common multipliers exceeding $\eta TL^3$ in absolute value is $O(\log\log(3Y)/(\eta^2 YL^3))$ for each fixed $\eta>0$. These are upper bounds, not a prediction of the observed RMS.

## What the proof misses

The number-theoretic question fixes **$U=1$**. An almost-all result on a changing finite group does not exclude that specific multiplier from the exceptional set. In particular it would be invalid to divide the measured sum by its rotation RMS at eight heights, assume the ratios stay bounded, and deduce the target. Neither this calculation nor the finite controls show that. The value of the identity is to isolate the problem: even rotating every conductor together gives the required saving on average, while fixing the original residues still needs an argument.
