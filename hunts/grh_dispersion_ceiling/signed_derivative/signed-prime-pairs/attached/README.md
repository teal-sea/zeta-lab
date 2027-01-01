# The centered prime-pair block up to the logarithmic transition

**Result.** Write `L = log T`, `Y = T^(3/5)`, `X = YT`, `R = Y/D`, and `N = X/P`. For every fixed `C0 ≥ 0` and integer `B ≥ 0`, uniformly for

\[
 P<p\le 2P,\quad p\in(T^{3/10},T^{1/2}],\qquad
 \sqrt Y/L^{C_0}\le D\le \sqrt{PY}/L^{B+12},
\]

the dyadic prime-pair block in [SCOPE.md](../SCOPE.md) satisfies \(S(P,D)\ll_{B,C_0}T L^{-B}\). Here \(p,s\) are primes, \(D<d\le2D\), \(q=dr\) is squarefree with \(Y/2<q\le Y\), \(ps\in(qT/(2\pi),qT/\pi]\), and \((ps,q)=1\). The coefficient is \(-\log(T/(2\pi))\log p\log s\,\mu(q)P_0(q)/(q\phi(r))\), multiplying \(\cos(2\pi ps\bar r/d)-\mu(d)/\phi(d)\). For a real saving exponent take its nonnegative ceiling in place of `B`. The saving is unconditional; as with Siegel–Walfisz, the implied constant need not be effective.

## 1. Sharp cutoffs

Assume the prime interval is nonempty, so \(T^{3/10}/2<P<T^{1/2}\). We may begin on the rectangle \(R/4<r\le R\), \(s\in J=[N/(10\pi),N]\), with the original restrictions imposed. These bounds contain all terms and every prime \(s\in J\) exceeds \(2Y\) for sufficiently large \(T\). In particular \(s\) is a unit modulo \(d\) and \(q\) everywhere on the rectangle. Keep \((r,d)=(p,d)=1\) and initially \(p\nmid r\); squarefreeness is imposed by \(\mu(d)\mu(r)\) on this unit support.

Use two interval indicators in log variables: the \(q\) indicator evaluated at \(x_1=\log(q/Y)\) has endpoints \(\log((\lfloor Y/2\rfloor+1/2)/Y)\) and \(\log((\lfloor Y\rfloor+1/2)/Y)\). This implements exactly the integer condition \(Y/2<q\le Y\), even for real \(T\) and integral endpoints. The \(ps\) indicator at \(x_2=\log(ps/(qT))\) has endpoints \(\log(1/(2\pi))\) and \(\log(1/\pi)\). Convolve each indicator with the uniform probability density on \([-\delta,\delta]\), \(\delta=T^{-4}\). The first convolution alters no integer \(q\), since the log distance to the half-step boundaries is \(\gg Y^{-1}\) on the rectangle. The second agrees with the specified indicator except within \(\delta\) of either boundary. For each fixed \(d,r\), each boundary strip contains at most one integer \(m=ps\): its width in \(m\) is \(O(X\delta)<1\). Each positive integer has at most two ordered factorizations into two primes. This also accounts for exact boundary ties without choosing a side for the convolution.

For each convolved indicator, Fourier inversion with \(e^{iwx}\) and measure \(dw\) has a kernel bounded by
\[
 O\big(\min(1,|w|^{-1})\min(1,(\delta|w|)^{-1})\big).
\]
Indeed the transform of an interval is bounded by the smaller of its length and \(2/|w|\), and the convolution multiplies by \(\sin(\delta w)/(\delta w)\). Thus the kernels \(K_1(v),K_2(t)\) have \(L^1\) norm \(O(L)\) and cutting them at \(|v|,|t|\le W=T^{30}\) makes a uniform pointwise error \(O(T^{-26})\) in the product. On the rectangle, \(|P_0(q)|\ll1\) and \(YR/(q\phi(r))\ll L\) by \(n/\phi(n)\ll\log(2n)\): for the increasingly ordered prime divisors \(q_i\) of \(n\), \(q_i\ge i+1\), so \(\prod_i q_i/(q_i-1)\le 1+\omega(n)\). The three logarithmic factors and the bracket give a term bound \(O(L^5/(YR))\). The strip error is \(O(L^5/R)\); the truncation error is \(O(T^{-26}D T L^5)\), using \(O(DRPN)\) entries. Both are negligible for the assertion. This separation is for the original sharp block, not a smoothed substitute.

## 2. Additive sieve after exact centering

The taper is \(1-2u/3-5u^2/3\), with \(u=(\log d+\log r)/L\). Expand this into finitely many monomials. After scaling the \(q\) coefficient by \(YR\), use the exact identity
\[
 \frac{YR}{dr\phi(r)}=\frac Dd\frac{R^2}{r\phi(r)}.
\]
For one monomial, write its three factors as \(\alpha(p)p^{it}\), \(\beta(r)r^{i(v-t)}\), and \(\gamma(d)d^{i(v-t)}\), where \(\alpha(p)=\log p\) on the prime interval and zero elsewhere, \(\beta(r)=\mu(r)R^2(r\phi(r))^{-1}(\log r/L)^j\), and \(\gamma(d)=\mu(d)(D/d)(\log d/L)^i\) times the monomial coefficient. Thus \(|\alpha|,|\beta|\ll L\), \(|\gamma|\ll1\). The leftover phase is \(s^{it}Y^{-iv}T^{-it}\), with the original signed factor \(-\log(T/(2\pi))\log s\) outside these three factors.

Let \(G_d=(\mathbb Z/d\mathbb Z)^\times\). Group the \(p,r\) coefficients at each \(a=p\bar r\in G_d\), writing the result as \(x_d(a)\), and set \(c_d=x_d-|G_d|^{-1}\sum_{a\in G_d}x_d(a)\). For each prime \(s\in J\), \(\sum_{a\in G_d}e(\pm sa/d)=\mu(d)\) by the Ramanujan sum at a unit. Consequently the bracket summed with \(x_d\) equals the cosine summed with \(c_d\), exactly. At complex Fourier weights use the average of both exponential signs, not the real part of just one weighted sum.

Put \(M^2(t,v)=\sum_d\sum_{a\in G_d}|c_d(a)|^2\). The reduced fractions \(\pm a/d\) for either fixed sign have circular spacing \(\gg D^{-2}\); the additive large sieve gives \(\ll (N+D^2)\sum_{d,a}|\gamma(d)c_d(a)|^2\) for the squared norm in \(s\in J\). Here \(D^2/N\le (P^2/T)L^{-2(B+12)}\). Cauchy–Schwarz against the prime-supported \(\log s\), whose squared norm is \(O(NL^2)\), therefore bounds the block by
\[
 \ll \frac{NL^2}{YR}\iint_{|t|,|v|\le W}|K_2(t)K_1(v)|M(t,v)\,dt\,dv
\]
plus the cutoff errors. In this expression \(M\) can be bounded by its value for the product of the two unit-restricted sequences plus \(O(L^2 R\sqrt D)\). In fact removing the restriction \(p\nmid r\) inserts at most \(\sum_{P<p\le2P}\lfloor R/p\rfloor\ll R\) pairs per \(d\), even if we drop both unit restrictions in this count. Their grouped norm is at most their absolute mass, and centering is an orthogonal projection. The resulting block error is \(O(TL^6\sqrt D/P)\), since \(NPR/(YR)=T\). It is power-small because \(D\le T^{11/20}\), \(P>T^{3/10}/2\). Below, \(M\) denotes the product-rectangle norm.

## 3. Conductor estimates with fixed complementary divisor

Parseval on \(G_d\) now gives
\[
 M^2(t,v)=\sum_{D<d\le2D}\frac1{\phi(d)}\sum_{\chi\bmod d,\ \chi\ne\chi_0}|A_\chi(t)B_\chi(v-t)|^2,
\]
where \(A_\chi(t)=\sum_p\alpha(p)\bar\chi(p)p^{it}\) and \(B_\chi(w)=\sum_r\beta(r)\chi(r)r^{iw}\). There is **no** conductor-one summand. For a character induced from \(\chi^*\bmod f\), write \(d=fk\). Fix \(k\) before the character sieve: in both sequences insert \(1_{(n,k)=1}\) and replace \(\chi\) by \(\chi^*\), which supplies the remaining unit restriction at \(f\). This identity includes \((f,k)>1\); no summation over divisors of the coefficients is needed.

For \(F<f\le2F\) and fixed \(k\), the primitive multiplicative large sieve applied to the square of either polynomial (at a fixed real frequency) gives fourth moment
\[
 \ll L^7 M_0^2(F^2+M_0^2),\qquad M_0=P\text{ or }R.
\]
Indeed the squared polynomial has coefficients \(O(L^2\tau(n))\) and support \(n\ll M_0^2\), using \(\sum_{n\le x}\tau(n)^2\ll x\log^3(2x)\) (also from \(\tau^2\le\tau_4\)). The sieve weight \(f/\phi(f)\) can be dropped. Cauchy–Schwarz over primitive characters combines the two fourth moments. Summing over the \(O(D/F)\) admissible \(k\)'s and bounding \(1/\phi(d)\ll L/D\) gives at most
\[
 L^8\frac{PR(F+P)(F+R)}{F}
\]
up to an absolute factor, uniformly in both frequencies. For conductors \(f>L^H\), sum the \(O(L)\) dyadic blocks beginning at \(F=L^H\). Relative to \((PR)^2\), the resulting squared norm is \(\ll L^9(D/(PR)+1/P+1/R+L^{-H})\). This uses the exact expansion \((F+P)(F+R)/(FPR)=F/(PR)+1/P+1/R+1/F\). Here \(D/(PR)=D^2/(PY)\le L^{-2(B+12)}\), and \(P,R\) are bounded below by positive powers of \(T\). After taking the square root and paying \(L^2\) for the kernels and \(L^2\) for the additive step, this gives \(O_B(TL^{-B})\) with \(H=2B+24\).

## 4. Low conductors at all frequencies

For \(1<f\le L^H\) the total character counting weight is \(\ll L^{H+1}\): for each \(f\) there are at most \(\phi(f)\) characters and \(O(D/f)\) values of \(k\); weight each by \(O(L/D)\). Write \(J_0=H+2B+20\), \(K_0=H+B+12\). For \(|t|\le L^{J_0}\), Siegel–Walfisz for nonprincipal primitive characters of conductor \(f\le L^H\) gives \(A_\chi(t)\ll_B P L^{-K_0}\) after partial summation, uniformly over the prime-interval endpoints. In detail the unmodulated prime log sum on every subinterval has bound \(\ll P L^{-(K_0+J_0+2)}\) by choosing that log saving in Siegel–Walfisz and subtracting prime powers; the interval variation of \(x^{it}\) is \(O(|t|)\). The mask deletes primes dividing \(k\), of total log weight \(\le\log k\). The estimate does not depend on \(v\). With \(B_\chi\ll RL\), the block bound from this region divided by \(T\) is \(O_B(L^{(H+11)/2-K_0})\).

For either sign on a band \(U<|t|\le2U\), \(U\ge L^{J_0}\), a possibly truncated band satisfies
\[
 \frac1U\int_{U<|t|\le2U}|A_\chi(t)|^2\,dt
 \ll P^2L^2(1/P+L/U).
\]
This requires no prime cancellation: expand the square, bound the diagonal by \(O(UPL^2)\), and each integrated off-diagonal phase by \(O(P/|p-p'|)\). The harmonic row sum bounds the off-diagonal by \(O(P^2 L^3)\), allowing all integers in the row. The same bound holds separately on either signed band. Use \(B_\chi(v-t)\ll RL\) and the counting weight to bound the \(dt/U\)-average of the low-conductor squared norm by \(\ll (PR)^2L^{H+5}(1/P+L/U)\), uniformly in \(v\). Since \(|K_2(t)|\ll1/U\), Cauchy–Schwarz in \(dt/U\) yields its square-root bound for the integrated norm. There are \(O(L)\) bands and the \(v\) kernel costs \(O(L)\). Including the additive step, the block bound divided by \(T\) is
\[
 O_B\big(L^{4+(H+5)/2}(P^{-1/2}+L^{(1-J_0)/2})\big)=O_B(L^{-B}).
\]
This finishes the proof without a high-frequency prime number theorem or a \(T^\epsilon\) loss.

**Reach and limits.** The result covers the specified overlap below \(\sqrt Y\) and strictly extends it through the logarithmically trimmed upper transition. Summing \(O(L^2)\) eligible dyadic blocks costs two logarithms (apply the theorem with `B+2` for a summed `B` saving and the corresponding upper cut). The untreated strip starts above \(\sqrt{PY}/L^{B+12}\); at \(D=\sqrt{PY}\) this proof does not extract a saving from \(D/(PR)\), and for the largest \(P\) the additive spacing can also become limiting above that scale. This is a limitation of the bounds used, not a counterexample to cancellation or a global zeta improvement. `check.py` tests the finite identities and log/power bookkeeping; it is not an independent proof of the analytic inputs.
