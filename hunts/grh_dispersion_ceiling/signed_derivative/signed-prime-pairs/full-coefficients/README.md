# Full signed coefficients in the centered divisor band

**Result.** For every fixed \(J,\epsilon>0\), the dyad below is \(O_{J,\epsilon}(T(\log T)^{-J})\), uniformly for \(T^{29/100}\le D\le T^{11/20-\epsilon}\). The constant can be ineffective. Any further restriction to an interval in \(d\) preserves the estimate; in particular this bounds the union \(T^{29/100}\le d\le T^{11/20-\epsilon}\) by dyadic subdivision, with the same arbitrary log saving. The same holds for the uncentered cosine dyad (see §6). These statements concern the specified divisor band of the signed arithmetic sum only.

## 1. Exact sum and character split

Put \(L=\log T\), \(\ell=\log(T/(2\pi))\), \(Y=T^{3/5}\), \(X=YT\), \(c=225/256\), and
\[
 P(t)=(1-t/(3/5))(1+t),\qquad b(n)=1_{n\le Y}\mu(n)P(\log n/L),
 \qquad A=-c\,\Lambda*\log*\log*b-\ell\,\Lambda*\log .
\]
All convolutions are ordinary Dirichlet convolutions; no factor of \(A\) is truncated except for the defining support of \(b\). Write \(I_q=(qT/(2\pi),qT/\pi]\). The dyad is
\[
 S_D^\circ=\sum_{\substack{D<d\le2D,\ q=dr\in(Y/2,Y]\\q\ {\rm squarefree}}}
 \frac{b(q)}{q\phi(r)}\sum_{m\in I_q,\ (m,q)=1} A(m)K_d(m\bar r),\qquad
 K_d(a)=\cos(2\pi a/d)-\frac{\mu(d)}{\phi(d)}\quad ((a,d)=1).
\]
Extend \(K_d\) by zero off the units. This is precisely the centered divisor term: on units the real primitive projection is \(\sum_{dr=q}\phi(d)\cos(2\pi m\bar r/d)\), by primitive-character inclusion–exclusion and CRT. Subtracting \(\mu(d)\) from each term leaves that sum unchanged since \(\sum_{d\mid q}\mu(d)=0\); the divisor weight follows from \(\phi(q)=\phi(d)\phi(r)\). Nonunits of \(q\) give zero before this decomposition. Do not discard even \(q\) in the restricted band. The shell is \(X/(4\pi)<m\le X/\pi\); with \(R=Y/D\) we have \(R/4<r\le R\), and the sum of absolute outer weights on the containing rectangle is \(\ll LD/Y\), using \(n/\phi(n)\ll\log(2n)\).

The Fourier series of \(K_d\) on the units has only even nonprincipal modes. The constant vanishes by the Ramanujan sum, and odd terms vanish by parity. For a character induced by a primitive \(\chi\bmod f\), put \(d=fg\); \((f,g)=1\) since \(d\) is squarefree. The mode on an integer \(n\) is \(\chi(n)1_{(n,g)=1}\). Its coefficient for the even modes is
\[
 c_d(\chi)=\frac{\mu(g)\overline{\chi(g)}\tau(\bar\chi)}{\phi(d)},
 \qquad |c_d(\chi)|\ll L\sqrt f/D.
\]
Here \(\tau(\bar\chi)=\sum_{t\bmod f}\bar\chi(t)e^{2\pi i t/f}\); the formula is the CRT factorization of the additive Fourier coefficient (the exponential equals the cosine for even modes), and \(|\tau(\bar\chi)|=\sqrt f\). Fix \(B>0\) later and write \(K_{\le}\) for \(f\le L^B\), \(K_>=K_d-K_{\le}\). Per \(d\), the low-mode coefficient mass is \(\ll L^{1+5B/2}/D\), by counting at most \(\sum_{f\le L^B}\phi(f)\) primitive characters. In particular \(K_>\ll_B L^{O_B(1)}\) on all integers.

## 2. Small conductors before expanding \(\Lambda\)

Apply this split to each of the two original convolutions in dyadic factor boxes, keeping boxes that meet the shell. Use boxes \([H,2H)\) for each integer factor, with individual cutoffs kept as intersections; throughout, the product of lengths of a retained box is \(\asymp X\), with absolute constants for the bounded number of factors. In the four-factor convolution, \(b\) has length \(\le Y\), so one of the three other lengths is \(\gg T^{1/3}\). In the two-factor convolution one of the two lengths is \(\gg T^{4/5}\). Select such a length \(H\), either \(\Lambda\) or a standalone log. At fixed \(d,r\) and all the other variables, the selected variable \(v\) is in one interval in \([H,2H)\), with the original strict lower and inclusive upper cuts. The other factors must be units mod \(dr\). The variable sum is weighted by \(\chi(v)1_{(v,gr)=1}\).

For \(\Lambda(v)\), Siegel–Walfisz on both integer endpoints gives \(O_{B,N}(HL^{-N})\) for every fixed \(N\), after increasing its log-saving parameter to absorb the sum over classes mod \(f\). Restricting to \((v,gr)=1\) removes just prime powers at bad primes; the total weight is \(O(L\omega(gr))\). For a standalone \(\log v\), include over \(h\mid gr\); terms with \((h,f)>1\) vanish, and the remaining intervals in \(w=v/h\) have unweighted sums bounded by \(O(f)\) by periodicity and zero complete mean. Partial summation costs \(O(L)\), giving \(O(L f\tau(gr))\), also \(O_{B,N}(HL^{-N})\) by the power lower bound on \(H\). In either case summing the other factors costs \(O((X/H)L^{O(1)})\). The total scale after multiplying the outer mass and low-mode mass is \((D/Y)(X/D)=T\) up to logs. Taking \(N\) large controls all low modes, without a power saving from Siegel–Walfisz and without applying it to any Heath–Brown term.

## 3. High conductors: Heath–Brown and long smooth factors

Use the exact order-seven Heath–Brown identity at \(z=T^{1/4}\):
\[
 \Lambda=\sum_{j=1}^7(-1)^{j-1}{7\choose j}
 \mu_{\le z}^{*j}*\mathbf 1^{*(j-1)}*\log\qquad(n\le z^7).
\]
In fact \(\delta_1-\mu_{\le z}*\mathbf 1\) vanishes through \(z\), hence its seventh convolution power through \(z^7\); multiply the binomial identity by \(\Lambda\) and use \(\Lambda*\mathbf 1=\log\). Every \(\Lambda\)-argument is \(\le m\le X/\pi<z^7\) for large \(T\); prime powers and coefficients at nonsquarefree \(m\) have not been removed. Dyadically box all the factors, with \(O(L^C)\) boxes for an absolute \(C\). Grouped coefficients have pointwise majorants \(L^{O(1)}\tau_k(n)\) for a fixed \(k\) (the bound includes \(\ell\) if present). We use \(\sum_{n\le W}\tau_k(n)^2\ll W(1+\log W)^{k^2-1}\), by \(\tau_k^2\le\tau_{k^2}\) and the elementary divisor sum. The latter inequality follows prime by prime by realizing any pair of exponent allocations as the margins of a nonnegative integer matrix.

Rescale the logarithms of all lengths in a box by the common factor \(\log X/\log(\prod_i H_i)\), and divide by \(L\) to get normalized exponents summing to \(8/5\). In any subproduct its normalized length and actual length are within constant factors (the adjustment to its log is bounded by the adjustment for the whole product). If one exponent exceeds \(16/25\), the factor is a standalone \(1\) or \(\log\): the Möbius factors are at most \(z\) and the \(b\) factor is at most \(Y\). Its length is \(H\gg T^{16/25}\); the complementary product, denoted \(a\), has size \(M\asymp X/H\). We bound \(K_d\) and subtract \(K_{\le}\) **on this box and this divisor band**, not using the full primitive projection.

At fixed \(d,r\) assume \((a,dr)=1\). Include over \(h\mid r\) for the coprimality of the smooth variable \(v\) with \(r\); put \(v=hw\), so the argument is \(a h\bar r\,w\) with unit multiplier \(h\bar r\) mod \(d\). Partial summation for the optional log costs \(O(L)\) and leaves uniform prefix bounds in the interval in \(w\). To sum the centered kernel, include over \(j\mid d\) for \((w,d)=1\). In the exponential the \(j=d\) term contributes \(\mu(d)\) times the real interval length divided by \(d\), with \(O(1)\) error. The subtracted mean contributes the identical main term by \(\sum_{j\mid d}\mu(j)/j=\phi(d)/d\), with \(O(\tau(d))\) error. For \(k=d/j>1\) the other terms are bounded in magnitude by \(O(1/\|a h\bar r/k\|)\). Summing over complementary integers \(a\) in their box, even for an \(a\)-dependent prefix, costs \(O((M+k)\log(2k))\) for that term: the multiplier permutes units and the number of hits per residue is \(O(1+M/k)\). With the divisor-function envelopes and the sum over \(h\mid r\), this bounds the full centered kernel at fixed \(d,r\) by \(O_\eta((M+D)T^\eta)\) for any \(\eta>0\), including all weights. For the low-mode subtraction use the nonprincipal periodic estimate \(O(L f\tau(gr))\) on the smooth variable (include over both \(g\) and \(r\)), and the low-mode mass. It fits in \(O_{B,\eta}((M+D)T^\eta)\). With the outer mass the powers before \(\eta\) losses are at most \(91/100\) for \((D/Y)M\) and \(1/2\) for \(D^2/Y\). Thus long smooth boxes save a power even after summing boxes. The complete-mean cancellation is done separately after each \(h\)-extraction, not by dropping the \(r\)-restriction.

## 4. Grouping and keeping the endpoint tests exact

If all exponents are at most \(16/25\), select a factor of exponent at least \(1/2\) if there is one. Otherwise accumulate factors until reaching \(1/2\); the sum at that step is less than \(1\). Thus the selected product \(u\) and complementary product \(v\) have lengths \(U,V\) satisfying
\[
 T^{1/2}\ll U\ll T,\qquad V\gg T^{3/5},\qquad UV\asymp X.
\]
The grouped coefficient sequences are defined by convolution with the box constraints, independent of \(d,r\). To decouple the sharp windows, on the containing rectangle use \(x=\log(uv/(drT))\), \(y=\log(dr/Y)\), both in fixed bounded ranges, embedded in a fixed circle without wrapping. For the \(q\)-test move both numerical endpoints \(Y/2,Y\) to their floors plus \(1/2\) before taking their logs: the integer test is unchanged. For each arc convolve its indicator with a nonnegative, smooth, unit-mass bump of width \(T^{-10}\). These smoothed tests have absolutely convergent Fourier series of \(\ell^1\) norm \(O(L)\) each (step coefficients \(O((1+|k|)^{-1})\), and rapid decay of the bump transform above \(T^{10}\)). The \(q\)-boundary strips contain no integer \(q\); the two \(m\)-boundary strips contain at most one integer product each per \(q\), since their widths in \(m\) are \(O(XT^{-10})\). Charge these products, including exact endpoint ties, **before** regrouping conductors using \(|K_>|\ll_B L^{O_B(1)}\), the divisor bound for the weight of all factorizations of a given product, and the outer mass. This difference is \(O_{B,\eta}((D/Y)T^\eta)\) per box. Thus sharp endpoints are included with a bounded difference, not dropped. Interior modes separate all variables by pure imaginary powers with no change in absolute coefficient bounds. The polynomial \(P(\log(dr)/L)\) also separates into a fixed finite sum of products in \(d,r\). Any additional clipping in \(d\) is kept exactly as a restriction on \(d\).

## 5. High-conductor grouped estimate with both coprimality sums

In one conductor dyad \(f\asymp F\), \(f>L^B\), fix \(g=d/f\). On squarefree \(q\), \(\mu(q)=\mu(d)\mu(r)\) with \(r\) squarefree and \((r,d)=1\). The primitive characters automatically impose \((uvr,f)=1\); impose \((u,g)=(v,g)=(r,g)=1\) separately. Keep \((f,g)=1\), squarefree \(f,g\), and the \(d\)-window as restrictions on the row \((f,\chi)\). Extract \(1/(YR)\) from \(1/(q\phi(r))\), leaving \((D/d)(R/r)(R/\phi(r))\). Including the separated polynomial and Fourier weights gives, for fixed \(g\), sequences \(a(u),b_1(v),c_1(r)\) independent of \(f\); the last includes the \(r\)-masks, \(\mu(r)\) and its normalized weights. The row multiplier has size \(\ll (\sqrt F/D)L^{O(1)}\). Up to it and the extracted factor the sum on a row is
\[
 \sum_{u,v,r}a(u)b_1(v)c_1(r)\chi(u)\chi(v)\bar\chi(r)1_{(u,r)=(v,r)=1}.
\]
Neither coprimality with \(r\) is automatic. Expand both via Möbius: \(i\mid u,r\), \(j\mid v,r\), and \(h=[i,j]\). With \((u,v,r)=(iu',jv',hr')\), the factor \(\mu(i)\mu(j)\chi(ij)\bar\chi(h)\) is extracted. It is zero at nonunits and has absolute value at most one; no condition couples the three new indices. Keep all support and \(g\)-masks in the shifted sequences. The new lengths are \(U'=U/i,V'=V/j,R'=R/h\); for a nonempty sum each is bounded below by an absolute positive constant. The shifts cost at most \(W(i,j,h)=\tau_k(i)\tau_k(j)\tau_k(h)\) for some fixed \(k\), by \(\tau_k(ab)\le\tau_k(a)\tau_k(b)\) prime by prime. All coefficient envelopes otherwise have the same fixed powers of logs and divisor functions in the new indices.

For each \(i,j\), call the three shifted character sums \(A_\chi,B_\chi,C_{\bar\chi}\), in order \(u',v',r'\). By Cauchy–Schwarz put \(B_\chi\) in one square sum and \(A_\chi C_{\bar\chi}\) in the other. The latter has absolute value \(|A_\chi\overline{C_{\bar\chi}}|\), so its coefficients are an ordinary convolution, conjugating the \(r'\)-coefficients. The two supports have upper lengths \(O(V')\) and \(O(U'R')\); the squared norms are \(\ll V'\) and \(\ll U'R'\), respectively, times fixed log powers and the corresponding squared shift envelopes. The multiplicative large sieve (primitive characters, with \(f/\phi(f)\ge1\)) gives the bound
\[
 L^{O(1)} W(i,j,h)\sqrt{(F^2+V')V'(F^2+U'R')U'R'}
\]
for the sum of absolute triple products. Extending to all primitive rows in the dyad for each fixed \(g,i,j\) is valid because the three sequences do not depend on \(f\). Summing over \(O(D/F)\) choices of \(g\) and inserting the extracted factor and the Gauss bound gives, for this \(i,j\),
\[
 \ll T L^{O(1)}\frac{W(i,j,h)}{ijh}
 \sqrt{\Big(1+\frac{F^2 j}{V}\Big)\Big(\frac1F+\frac{Fih}{UR}\Big)}.
\]
Here \(UV/Y\asymp T\). In particular one is not assuming \(F^2\ll V'\) or \(F^2\ll U'R'\).

Expand the product under the radical and bound the radical by the sum of the four radicals. Each resulting divisor weight after extracting the unshifted scale is \(\ll W(i,j,h)/\sqrt{ijh}\) (all \(i,j,h\ge1\)). This worst envelope sums to a fixed log power, not a power of \(R\). In detail, write \(i=k_0 a,j=k_0 b\), \((a,b)=1\), \(h=k_0ab\); then \(\sqrt{ijh}=k_0^{3/2}ab\). By submultiplicativity the numerator is at most \(\tau_k(k_0)^3\tau_k(a)^2\tau_k(b)^2\). The \(k_0\)-sum converges by \(\tau_k(n)\ll_\eta n^\eta\), and the two weighted harmonic sums up to \(O(X)\) each cost a fixed log power by the divisor-square bound. Thus the bound after summation is
\[
 TL^{O(1)}\left(F^{-1/2}+(F/UR)^{1/2}+(F/V)^{1/2}+(F^3/(VUR))^{1/2}\right).
\]
The exponent budget, using \(F\ll D\), is
\[
 \frac F{UR}\ll\frac{D^2}{UY}\ll T^{-2\epsilon},\qquad
 \frac F V\ll T^{-1/20-\epsilon},\qquad
 \frac{F^3}{VUR}\ll\frac{D^4}{XY}\ll T^{-4\epsilon}.
\]
The first and last can have zero exponent margin at \(11/20\) with no slack, so this estimate does not give the endpoint. The factor \(F^{-1/2}\ll L^{-B/2}\) accounts for dyads just above the low threshold. The powers of \(L\) from this sieve argument and the box, Fourier, and conductor sums are independent of \(B\). Choose \(B\) large in terms of \(J\), then take the small-conductor log saving sufficiently large for that \(B\). This proves the claimed arbitrary log saving (not a uniform power saving for the whole dyad). Clipped dyads obey identical estimates, so one can partition the claimed union into \(O(L)\) dyadic pieces, using one extra log saving. An integer at the lower end can be included by allowing the dyadic parameter \(D\) a constant factor below \(T^{29/100}\); all displayed bounds are unchanged under that relaxation.

## 6. Offsets and scope

For the uncentered cosine, the extra term on the band is exactly the sum with \(\mu(d)\) replacing the centered numerator \(\phi(d)K_d\). On the contributing squarefree \(q\), \(\mu(q)\mu(d)=\mu(r)\). Fix \(m,d\) with \(d\) squarefree and \((m,d)=1\), and put \(Q=Y/d\gg T^{1/20+\epsilon}\). The sharp \(r\)-domain is \((Q/2,Q]\cap[\pi m/(dT),2\pi m/(dT))\). The shell \((Q/2,Q]\) is \(Y/2<dr\le Y\). The lower endpoint \(\pi m/(dT)\) is the closed upper end of \(I_q\), namely \(m\le qT/\pi\). The upper endpoint \(2\pi m/(dT)\) is the open lower end of \(I_q\), namely \(m>qT/(2\pi)\). The prefix bound below is uniform in the endpoints, so this correction does not change it. The remaining unit restriction is \((r,md)=1\). The summand as a function of \(r\), apart from \(1/(d\phi(d))\), is \(\mu(r)(r/\phi(r))P(\log(dr)/L)/r^2\).

For completeness, the prefix sums of \(\mu(r)(r/\phi(r))1_{(r,md)=1}\) through any endpoint \(\le Q\) are \(O_N(QL^{-N})\) for each fixed \(N\). Expand \(r/\phi(r)=\sum_{j\mid r}\mu^2(j)/\phi(j)\); the \(j>\sqrt Q\) tail costs \(\ll Q^{3/4}\) using \(\phi(j)\gg j^{1/2}\). For squarefree \(j\le\sqrt Q\) coprime to \(md\), set \(r=js\), \(x=Q/j\), \(G=mdj\). Then \(\mu(js)=\mu(j)\mu(s)1_{(s,j)=1}\). The relevant sequence in \(s\) is \(\mu*1_{b\mid G^\infty}\), where the indicator accepts integers supported on primes dividing \(G\). For \(b\le\sqrt x\) use the classical Möbius prime number theorem with arbitrary log saving, uniformly through endpoints \(\le x/b\) (bound endpoints below \(\sqrt{x/b}\) trivially); summing \(1/b\) costs at most \(G/\phi(G)\ll L\). For \(b>\sqrt x\) use \(x\sum_{b>\sqrt x,\ b\mid G^\infty}1/b\ll_\eta x^{3/4}G^\eta\), by the Euler product at exponent \(1/2\). Since \(x\gg T^{1/40}\) and \(G\) is polynomially bounded, take \(\eta\) small. Summing the resulting \(O_N(x L^{-N})\) bound with \(1/\phi(j)\) costs \(\sum_j1/(j\phi(j))<\infty\). This proves the prefix estimate. The supremum plus total variation of the remaining smooth weight on \((Q/2,Q]\) is \(O(Q^{-2})\), so partial summation gives \(O_N(Q^{-1}L^{-N})\). In the outer sum use \(1/(d\phi(d)Q)=1/(Y\phi(d))\), \(\sum_{d\le Y}1/\phi(d)\ll L^2\), and \(\sum_{m\le X}|A(m)|\ll X L^5\). For the last inequality, \(\Lambda*\log\ll L^2\) pointwise from \(\sum_{a\mid n}\Lambda(a)=\log n\), hence \(|A(m)|\ll L^3\tau_3(m)\). Taking \(N\) large proves the offset claim for the **uncut** array.

The band overlaps the previously targeted small-divisor range in scale; this is not a new small-divisor elimination or a statement about sharing a truncation. No full-projection long-log estimate has been applied to a truncated set of divisors, and neither \(d=q\), the entire signed moment, nor a simple-zero conclusion is controlled here. `check.py` gives finite exact arithmetic checks of the transfer, with retained stdout; it does not verify the classical analytic inputs or formally prove the analytic theorem.
