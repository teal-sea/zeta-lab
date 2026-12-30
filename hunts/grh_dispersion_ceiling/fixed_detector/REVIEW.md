# Review: the first-moment transition is not the whole tail

**The required endpoint moments remain open.** This note treats one arithmetic sum that arises in a candidate stationary-phase reduction of the [detector mean](../fixed_phase/CALIBRATION.md#the-fixed-cutoff-implication). The summed stationary-phase error is not controlled here. In particular a pointwise logarithmic saving for small a need not survive the sum over n. No individual estimates for primes in arithmetic progressions are inferred from the ordinary Riemann hypothesis.

## A checkable subrange of the arithmetic sum

Let $X=T/(2\pi)$, $L=\log X$, $e(t)=\exp(2\pi i t)$, $f(u)=6(1-u^2)$ and let W be fixed and smooth of compact support in (1,2). For an interval J in the a variable set

$$S(J)=\sum_{n\le X}\frac{\mu(n)}n f(\log n/L)\sum_{a\in J}\Lambda(a)\sum_{b\ge1}\log b\ e(-ab/n)W(ab/(nX)).$$

Here Λ is von Mangoldt and μ is Möbius. **For $J=(X/L^6,X\sqrt L]$ the sum satisfies $S(J)=o(XL^2)$**. This passes the transition $a\asymp X$. It does not dispose of $X\sqrt L<a\le 2X^2$.

Write $\widehat g(t)=\int g(u)e(-tu)du$, $W_1(u)=W(u)\log u$, and

$$A(m)=\sum_{n|m, n\le X}\mu(n) f(\log n/L),\qquad B(m)=\sum_{n|m,n\le X}\mu(n)f(\log n/L)\log n.$$

At zero these finite sums include all n up to X. Applying Poisson in b, taking $r=jn-a$, and changing variables to $u=ay/(nX)$ gives

$$S(J)= X\sum_{a\in J}\frac{\Lambda(a)}a\sum_{r\in\mathbb Z}\left[(\log(X/a) A(a+r)+B(a+r))\widehat W(-rX/a)+ A(a+r)\widehat W_1(-rX/a)\right].$$

The minus sign in the transform matches the plus sign in $e(ruX/a)$. No term r=0 has been removed. The following absolute estimate is made **after** the Möbius sums are grouped, not on the original terms.

Split J into $O(1+\log L)$ dyadic pieces $D<a\le2D$, trimming pieces at the endpoints. The range $|r|>D/2$ is negligible: bound both finite sums trivially by $O(XL)$ and use arbitrary Schwartz decay, since $|r|X/a>X/4$. For each fixed $|r|\le D/2$ the variable $m=a+r$ lies in $[D/2,5D/2]$. It suffices to show

$$\sum_{D/2\le m\le5D/2}[(1+\log L)|A(m)|+|B(m)|]\ll D(1+\log L)^2.$$

First remove the cutoff on divisors, using the same polynomial also above 1. Put $c_j(m)=\sum_{n|m}\mu(n)(\log n)^j$. For $m>1$, $c_0=0$; for $1\le j\le3$,

$$\sum_{m\le z}|c_j(m)|\ll_j z(1+\log z)^{j-1}.$$

Indeed $c_j(m)$ is the jth derivative at 0 of $\prod_{p|m}(1-p^t)$. If m has k distinct prime factors with $k>j$, it vanishes. Otherwise the product rule bounds it by a constant times $(\log m)^{j-k}\prod_{p|m}\log p$. The sum of that last product over k distinct prime powers with product at most z is at most $\sum_{m_1\cdots m_k\le z}\prod_i\Lambda(m_i)\ll_k z(1+\log z)^{k-1}$. This follows by Chebyshev on the last factor and summing each remaining $\Lambda(m_i)/m_i$. This establishes the estimate. The two full sums are $6(c_0-c_2/L^2)$ and $6(c_1-c_3/L^2)$, so their respective absolute totals on the indicated interval are $O(D/L)$ and $O(D)$.

Now restore the cutoff. Every discarded divisor $n>X$ obeys $n\le(5/2)X\sqrt L$, hence $|f(\log n/L)|\ll(1+\log L)/L$ and the same weight multiplied by $\log n$ is $O(1+\log L)$. Its complementary divisor is $m/n\le 5D/(2X)$. Counting by this complementary divisor gives at most $\sum_{d\le 5D/(2X)}\lfloor5D/(2d)\rfloor\ll D(1+\log L)$ incidences. These estimates give the stated bound with the cutoff restored.

Finally $\Lambda(a)\ll L$, $|\log(X/a)|\ll1+\log L$, and $\sum_{r\in\mathbb Z}(1+|r|X/(2D))^{-2}\ll1+D/X$. Thus a piece costs $O_W(XL(1+\log L)^2(1+D/X))$. Even summing the maximum over all pieces gives $O_W(X L^{3/2}(1+\log L)^3)=o(XL^2)$. This calculation is unconditional for the displayed arithmetic sum. It does not justify the original contour approximation, nor bound its full range.

## Why the far end still needs cancellation

In the original b sum the term $n=1$ contributes zero when $a>X$: the support forces $b<2$, and $\log 1=0$. In the Poisson formula the $n=1,r=0$ piece over $XL^6<a\le2X^2$ is nevertheless $-3\widehat W(0)XL^2+O_W(XL\log L)$, by partial summation using $\sum_{a\le x}\Lambda(a)/a=\log x+O(1)$. It cancels with the other frequencies for that same n. This falsifies dropping the nonzero frequencies, not the desired estimate. The decomposition leaves a genuine large range for n>1. The endpoint variance and covariance remain separate open inputs. No extension of the shorter formulas is asserted.
