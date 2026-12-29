# The fixed prime-phase test: what survives review

**Status.** The target is not proved. [Summary and limitations](../RESULTS.md) · [Replay](../RUNS.md). With RH as input the short linear prime data force 1/400 and no more in their own abstract class ([calibration](CALIBRATION.md)). The calculation here isolates the additional signed correlation, evaluates its smoothed comparison term, and removes part of the range where cancellation would otherwise have to be proved. This does not establish a fraction for actual zeros. The detector problem is separate; see the [transition estimate](../fixed_detector/REVIEW.md).

**Why smoothing matters.** A tempting shortcut is to write $\sum_{k\le x}(\mathfrak S(k)-1)=-\frac12\log x+c+o(1)$ for every integer x. This is false: the sum drops by exactly one at each odd integer, whereas the proposed approximation changes by $o(1)$. The unsmoothed estimate in [6] has a much larger error. Section 3 instead computes the weighted sum directly. Section 4 retains both signs of the shift and uses the actual scale $pq/X$ for each prime product.

## 1. Fixed question

Take RH as a hypothesis. Write X=T/(2π), L=log X and h=9/10. Use W=w² with a fixed nonzero real smooth w compactly supported in (1,2), E the average with weights W(γ/T) over zero labels including multiplicities. Set

$$Y=\sum_{p\le X^h}\frac{\log p}{L}p^{-\rho},\qquad C(v)=\int W(t)\cos(2\pi tv)\,dt,\qquad C_0=C(0)>0.$$

Xu's short Hermitian pairing implies $E|Y|^2\to81/200$ [1]. Thus $\liminf E[(\Im Y)^2]\ge7/50$ is equivalent to $\limsup\Re E[Y^2]\le1/8$. The second is an ordinary square, not a modulus square. Define $H=pq/X$, $\eta=1/100$ and for any subset R of the **ordered** prime pairs p,q at most $X^h$ set

$$B_R(g)=-\frac1{L^3 C_0}\sum_{(p,q)\in R}\frac{\log p\log q}{pq}\sum_{1\le |k|\le H X^\eta}g(p,q,k)C(k/H).$$

Use $g_\Lambda=\Lambda(pq+k)$ and $g_S=\mathfrak S(|k|)$, where the latter is the standard prime-pair singular series, a comparison sequence, not a presumed law of primes. The errors $D_R=B_R(g_\Lambda-g_S)$ are signed. The quantities below are for each fixed W. Constants can depend on W.

## 2. Why the actual observable is a signed sum

For the full square R or a sub-square of a fixed prime band,

$$\Re E[Y_R^2]=B_R(g_\Lambda)+O_W(1/L),$$

where $Y_R$ denotes the prime sum on that band. Here are the details of the reduction, including a way to avoid using a compactly supported height test as an entire function. Apply the Weil explicit formula to $\phi(t)=W(t/T)x^{-it}$, $x=pq$, first multiplying $\Phi(u)=(2\pi)^{-1}\int\phi(t)e^{-itu}dt$ by a smooth cutoff equal to one on $[-U,U]$, then send U to infinity at fixed x,T. Combine the growing pole term with the prime sum *before* removing the cutoff. The prime part is then

$$-\int_1^\infty y^{-1/2}(\Phi(\log y)+\Phi(-\log y))\,d(\psi(y)-y).$$

Indeed the growing exponential in the pole integral gives the compensating dy term after $y=e^u$. For convergence integrate by parts with $\psi(y)-y+1=O(\sqrt y\log^2(2y))$ under RH. The remaining decaying pole term has multiplier $1/(1/2+it)+1/(1/2-it)$ inside the height integral divided by $2\pi$. It and the gamma integral are rapidly small by integration by parts since $x\ge4$. For the term at $+\log y$, rapid decay follows by the same Stieltjes integration by parts. The term at $-\log y$ is $X\widehat W(X\log(x/y))$ with Fourier convention $e^{-2\pi i t\xi}$. Restrict it to $|y-x|\le (x/X)X^\eta$: on the complement, including the endpoint terms from integration by parts, the Fourier argument has magnitude $\gg X^\eta$. In log coordinates the RH bound leaves only polynomial factors in X and log y, absorbed by Schwartz decay, uniformly for $4\le x\le X^{2h}$. The retained smooth compensator is rapidly small too: change variables to $v=X\log(x/y)$, expand $e^{-v/(2X)}$ to any fixed order and use vanishing of every polynomial moment of $\widehat W$ since W vanishes near 0. Tails start at $|v|\asymp X^\eta$.

The central term $k=0$ occurs only at p=q, giving $-L^{-3}\sum_p(\log p)^3/p^2$ up to the relative denominator error. For the other terms replace $1/\sqrt{x(x+k)}$ by $1/x$ and $X\log(x/(x+k))$ by $-k/H$. The resulting absolute error is $O(X^{2h-2+3\eta}/L^2)$: there are at most $2H X^\eta$ nonzero shifts, the relative weight change is $O(X^{\eta-1})$, the argument change $O(X^{2\eta-1})$, and $\sum_{p\le X^h}\log p\ll X^h$. Use evenness of C. Replacing the denominator by $XL C_0$ costs $O(1/L)$ on the **signed** expression because $|E Y_R^2|\le E|Y_R|^2=O(1)$ [1]. This does not use a bounded absolute sum. For $h<1/2$ take $\eta<1-2h$ as well, so only the p=q term remains to leading order. Higher powers in $\Lambda(pq+k)$ may be left in the definition; none are silently identified as primes.

## 3. Smoothed reference, not a prime-pair conjecture

For $\Re s>1$ the generating function of $\mathfrak S(k)$ factors as $\zeta(s)\zeta(1+s)G(s)$ [6], with

$$G(s)=2^{1-s}(1-2^{-1-s})\prod_{p>2}\left(1+\frac{p^{1-s}-1}{(p-1)^2}\right)(1-p^{-1-s}).$$

Each odd factor simplifies to $1-(1-p^{-s})^2/(p-1)^2$. Thus the product converges absolutely and is bounded on $\Re s\ge-1/2+\epsilon$; $G(0)=1$, $G'(0)=0$ including the prime 2, and $G(1)=1/\zeta(2)$. The Mellin transform of C is

$$\widetilde C(s)=(2\pi)^{-s}\Gamma(s)\cos(\pi s/2)\int W(t)t^{-s}dt.$$

To justify this first on $0<\Re s<1$, truncate the cosine integral, then pass to the limit by the uniform Dirichlet tail estimate for $t\in[1,2]$. It is not an absolutely convergent Fubini exchange. Continue analytically. The W integral gives rapid vertical decay. $\widetilde C(1)=0$ cancels the pole at one. At zero its Laurent coefficients are $C_0$ at order -1 and $-(\gamma_E+\log(2\pi))C_0-\int W(t)\log t\,dt$ at order zero. The corresponding series coefficients are $-1/2$ and $-(\gamma_E+\log(2\pi))/2$. Shift Mellin inversion from 2 to $-1/4$; the only residue is at zero. Therefore for $H\ge1$

$$-2\sum_{k\ge1}\mathfrak S(k) C(k/H)= C_0\log H-\int W(t)\log t\,dt+O_W(H^{-1/4}).$$

For H above one, the tail beyond $H X^\eta$ is smaller than every inverse power of X since $H\le X^{4/5}$ and $\mathfrak S(k)\ll_\epsilon k^\epsilon$. For $H\le1$ the inner sum is bounded, giving $O(1/L)$ after summing. We do not need a sharper error there. With $u=\log p/L$ and $v=\log q/L$, Mertens' estimate and partial summation turn the leading term on each fixed rectangular log band into $\iint(u+v-1)_+\,du\,dv$ with error $O(1/L)$. Hence

$$\Re E[Y^2]=32/375+D_{\rm all}+O_W(1/L),\qquad E[(\Im Y)^2]=959/6000-D_{\rm all}/2+O_W(1/L).$$

No cancellation in $D_{\rm all}$ is proved by computing the reference. The exact unresolved one-sided budget is $\limsup D_{\rm all}\le119/3000$. The checked short-square comparison from CALIBRATION.md implies only $\limsup D_{\rm all}\le 2/5-32/375$.

## 4. A smaller sufficient target

This localization spends some of that budget. It is not a bound for the rest. Let $b=43/50$. Remove the **whole square** $B=\{u>b,v>b\}$, not a triangle sliced through it. For its prime sum Z the short Hermitian formula applies to each factor separately [1]. Thus

$$\limsup B_B(g_\Lambda)\le\lim E|Z|^2=(h^2-b^2)/2=22/625.$$

Its reference is $(h-b)^2(h+b-1)=19/15625$. This upper bound pays for every correlation inside B, without having to predict any. For the remaining pairs with $pq\le X\sqrt L$ the entire contribution is $o(1)$ even in absolute value: the sum of $|C(k/H)|$ over nonzero k is $O_W(H)$ (use rapid decay for H below one), $\Lambda(pq+k)\ll L$, and $\sum_{pq\le M}\log p\log q\ll M\log(2M)$ by Chebyshev and partial summation. The normalized bound is $O_W(L^{-1/2})$. The corresponding reference contribution is also $o(1)$ by section 3, since $\log_+H\le (\log L)/2$ there.

Call the remaining region R. It satisfies

$$X\sqrt L<pq\le X^{44/25},\qquad 1\le |k|\le X^{77/100}.$$

Its reference tends to $3943/46875$. It now suffices to show either $\limsup B_R(g_\Lambda)\le449/5000$ or equivalently $\limsup D_R\le2131/375000$. This last allowance is smaller than 119/3000; shortening the range is not free. The removed top square is only 1/200 of the area of the excess triangle, but it contains all products beyond $X^{1.76}$. This calculation is a sufficient route to 7/50, not a statement that the condition holds.

## 5. What fails

A fixed-factor sign split prices the wrong scale. Since $\int C=0$, the positive and negative parts have equal integral $C_0 I(W)$, with $I(W)\ge1/12$ from $C(v)\ge C_0/2$ on $|v|\le1/12$. The mean estimate $\sum_{k\le y}\mathfrak S(k)=y+O(\log(2y))$ [6] and bounded variation of both parts yield $\sum_{k\ne0}\mathfrak S(|k|) C^\pm(k/H)=H C_0 I(W)+O_W(\log(2H))$ for $H\ge1$. After log weights the accumulated error is $O(1)$, not necessarily $O(1/L)$. By the prime number theorem the leading mass for either sign on the full square is asymptotic to $I(W) X^{4/5}/L^3$. Consequently a majorant using constant coefficients U and l on those two reference lobes with U-l fixed positive diverges. This statement concerns that specific majorant, not every sieve, and does not assert any particular absolute mass of the actual centered error.

Two literature checks do not close this. The rational twist support K1/K2 in Fazzari and Gerspach [5] requires $\sigma\le2-\log q/\log T-\delta$ for an integer twist q, while a nonzero shifted test needs $\sigma\ge\log q/\log T$. Directly taking q to be the prime product thus misses the required range. The earlier conditional intermediate range in [4] is nonempty only if the twist exponent is at most 1/47; here each prime in R has exponent at least 1/10 relative to X up to the log factor. Ye's ratio result [2] requires real denominator shifts at least $C/(\log T)^{1/2-\epsilon}$; it does not provide a derivative estimate at shifts of order $1/\log T$ by direct substitution.

## Sources

[1] https://arxiv.org/abs/2611.34546v3

[2] https://arxiv.org/abs/2612.38276

[4] https://arxiv.org/abs/2412.20099

[5] https://arxiv.org/abs/2612.29060v1

[6] https://arxiv.org/abs/2007.14616
