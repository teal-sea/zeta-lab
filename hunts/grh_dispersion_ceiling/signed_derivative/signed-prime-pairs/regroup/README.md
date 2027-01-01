# Long-prime regrouping with sharp cutoffs

**Result.** Put \(L=\log T\), \(Y=T^{3/5}\), and \(X=YT\). For every fixed \(A,\epsilon>0\), the signed prime-pair block below is \(O_{A,\epsilon}(TL^{-A})\), uniformly for

\[
 T^{3/10}\le P\le T^{1/2},\qquad T^{11/25}\le D\le T^{1/2-\epsilon}.
\]

The constant may be ineffective (Siegel–Walfisz). The proof uses the classical multiplicative large sieve and Siegel–Walfisz; it does not use a conjectural estimate.

## Block and conductor split

Sum over \(D<d\le2D\), squarefree \(q=dr\in(Y/2,Y]\), and primes \(P<p\le2P\) with \(T^{3/10}<p\le T^{1/2}\), and prime \(s\), subject to \((ps,q)=1\) and \(qT/(2\pi)<ps\le qT/\pi\). The summand is

\[
 \frac{b(q)}{q\phi(r)}[-\log(T/(2\pi))]\log p\log s\ K_d(ps\bar r),\quad
 K_d(a)=\cos(2\pi a/d)-\frac{\mu(d)}{\phi(d)}\quad ((a,d)=1),
\]
where \(b(q)=\mu(q)(1-u/(3/5))(1+u)\), \(u=\log q/L\), and \(\bar r\) denotes inversion mod \(d\). Extend \(K_d\) by zero off the units. Let \(R=Y/D\), \(N=X/P\). In the block \(R/4<r\le R\), \(s\asymp N\), \(p>r\) and \(s>q\) for large \(T\). Thus the unit condition off \(d\) is automatic on the original primes. In particular \(p\mid d\) is **not** dropped: the extended kernel kills it. We have \(n/\phi(n)\ll\log(2n)\), for instance by bounding its Euler factors by \((1+1/p)/(1-1/p^2)\) and using \(\sum_{a\mid n}1/a\). The total absolute outer weight is \(\ll L D/Y\); this bound holds on the whole indicated rectangle \((d,r)\).

Finite Fourier expansion on the units gives \(K_d=\sum_{\chi}c_d(\chi)\chi\) with only even nonprincipal characters. The principal coefficient vanishes by the Ramanujan sum \(\mu(d)\). For an even character induced by primitive \(\chi^*\bmod f\), put \(d=fg\); squarefreeness implies \((f,g)=1\). Then

\[
 c_d(\chi)=\frac{\mu(g)\overline{\chi^*(g)}\,\tau(\overline{\chi^*})}{\phi(d)},
 \qquad \chi(n)=\chi^*(n)1_{(n,g)=1}.
\]

Indeed the cosine coefficient equals the additive-exponential coefficient by evenness, and CRT separates its sum into a primitive Gauss sum and the Ramanujan sum modulo \(g\). In particular \(|c_d(\chi)|\le1\) and \(|c_d(\chi)|\ll L\sqrt f/D\).

Fix \(B\) to be chosen, let \(K_{\le}\) denote the part with \(f\le L^B\), and put \(K_>=K_d-K_{\le}\). At fixed \(d,r,p\) the prime \(s\)-interval is sharp, with endpoints \(\asymp N\), and \(s>d\). For every nonprincipal primitive \(f\le L^B\), Siegel–Walfisz applied at both endpoints gives \(\sum_s\chi^*(s)\log s\ll_{B,H} NL^{-H}\) for any \(H\): sum the progression estimates against the character, absorbing \(\phi(f)\) by taking a larger exponent. There are \(O(L^{2B})\) low-conductor modes per \(d\), with total coefficient mass \(\ll L^{1+(5/2)B}/D\) by the Gauss bound. The factor \(1/D\) cancels the \(D\) in the unweighted scale \((D/Y)PN=DT\). The low contribution is \(O_{A,B}(TL^{-A})\) upon taking \(H\) sufficiently large.

## Prime powers and factorization

For high conductors, use \(\Lambda(s)\) with no \((s,r)=1\) condition. Since \(|K_>|\ll 1+L^{2B}\) and there are \(O(\sqrt N L)\) prime powers of exponent at least two, their total cost is \(\ll (D/Y)P\sqrt N L^{O_B(1)}\). The exponent is at most \(1/2-3/5+(8/5+1/2)/2=19/20\). This charges also the powers whose prime base divides \(r\); no \(r\)-dependent restriction on the variables of the identity is imposed.

Use the Heath–Brown identity of order six with \(z=T^{1/4}\):

\[
 \Lambda(s)=\sum_{j=1}^6(-1)^{j-1}{6\choose j}
  (\mu_{\le z}^{*j}*\mathbf 1^{*(j-1)}*\log)(s),\qquad s\le z^6.
\]

Indeed \(\delta-\mu_{\le z}*\mathbf 1\) vanishes through \(z\), and its sixth convolution power is zero through \(z^6\); multiply the binomial identity by \(\Lambda\) and use \(\Lambda*\mathbf 1=\log\). Here \(s\ll T^{13/10}<z^6\). Dyadically box the factors, with \(p\) already boxed, retaining boxes meeting the original windows. There are \(L^{O(1)}\) boxes. Their length products are \(\asymp X\), with constants uniform because the number of factors is bounded. Each individual weight is a truncated Möbius, one, log, or the prescribed prime weight \(\log p\). In products of a bounded number of such factors, coefficients have pointwise majorants \(L^{O(1)}\tau_k(n)\) and square sums up to \(W\) bounded by \(W L^{O(1)}\). Indeed \(\tau_k^2\le\tau_{k^2}\) by encoding two prime-exponent allocations as row and column sums of a nonnegative integer matrix, and \(\sum_{n\le W}\tau_j(n)\le W(1+\log W)^{j-1}\).

## Boxes with a long smooth variable

Normalize log-lengths in a retained box by multiplying all of them by the common factor \((8L/5)/\log(\prod_i H_i)\), so they sum to \(8L/5\); dividing by \(L\) gives exponents. A factor of normalized exponent above \(16/25\) must be a standalone one or log variable (the Möbius factors and \(p\) are shorter). Write this variable as \(v\) of size \(H\gg T^{16/25}\), and its complement as \(m\) of size \(M\ll X/H\ll T^{24/25}\). At fixed \(d,r,m\) with \((m,d)=1\), the sharp constraint gives one interval for \(v\). By partial summation it suffices to bound the unweighted prefix sums on it, at cost \(O(L)\). Put \(a=m\bar r\). Inclusion–exclusion on \((v,d)=1\) expresses the exponential sum in terms of \(v=hw\), \(h\mid d\). The \(h=d\) term contributes \(\mu(d)\) times the interval length divided by \(d\), up to \(O(1)\). The centering term contributes the same main term, by \(\sum_{h\mid d}\mu(h)/h=\phi(d)/d\), up to \(O(\tau(d))\). Every other term is bounded by \(O(1/\|a/(d/h)\|)\). At modulus \(k=d/h>1\), summing this bound over \(m\) of size \(M\) coprime to \(d\) costs \(O((M+k)\log(2k))\), by at most \(O(1+M/k)\) hits per residue and the harmonic sum over nonzero residues. This also bounds the supremum over interval prefixes because the geometric bound is uniform. Thus the whole centered kernel costs \(\ll_\eta (M+D)T^\eta\) at fixed \(d,r\), for any \(\eta>0\), including complement weights. To subtract \(K_{\le}\), each of its nonprincipal induced characters has an interval sum over \(v\) bounded by \(O(f\tau(g)L)\) after inclusion over \(h\mid g\), using periodic cancellation of \(\chi^*\). Multiplying by the small-mode mass and summing the complements fits the same \(\ll_{B,\eta}(M+D)T^\eta\) bound. With the outer weights and logarithm, the exponents before \(\eta\) and log losses are at most \(43/50\) for \(M\) and \(2/5\) for \(D\). This part saves a power.

## Remaining boxes: partition, exact windows, and sieve

All normalized exponents are now at most \(16/25\). A subset has sum in \([2/5,16/25]\): otherwise all exponents are smaller than \(2/5\); merge any pair whose sum is smaller than \(2/5\), remembering the original indices. At termination all pairs would have sum greater than \(16/25\), but at least five terms remain (four terms strictly below \(2/5\) cannot total \(8/5\)). The average pair sum is then at most \(2(8/5)/5=16/25\), a contradiction. Call the product of the selected factors \(u_1\), its complement \(v_1\), of respective lengths \(U,V\). Then

\[
 U\gg T^{2/5},\qquad V\gg T^{24/25},\qquad UV\asymp X.
\]

We separate the two windows without changing the claimed sharp sum. In each retained box \(x=\log(ps/(drT))\) and \(y=\log(dr/Y)\) lie in fixed bounded ranges; embed each in a fixed circle large enough to avoid wrapping. For the \(q\)-window first replace \(Y/2,Y\) by \(\lfloor Y/2\rfloor+1/2,\lfloor Y\rfloor+1/2\) in the endpoints for \(y\), which gives the same test for integer \(q\). Convolve the respective arc indicators with a nonnegative smooth unit-mass bump supported in \([-T^{-10},T^{-10}]\). Each is exactly its step function off its boundary strips; the Fourier coefficients have absolute sum \(O(L)\), by the \(O(1/(1+|k|))\) step coefficients and rapid decay of the bump beyond \(|k|\gg T^{10}\). In the \(q\)-test the strips contain no integer \(dr\). In the \(ps\)-test they contain at most one integer product per endpoint per \(q\), since their widths in \(ps\) are \(O(XT^{-10})\); this charges ties at the inclusive and exclusive ends as well. Charge the change **before** conductor grouping against \(K_>\): the total for a box is \(\ll_{B,\eta}(D/Y)T^\eta\) by the product divisor bound at each such integer and the bounded kernel. This is power-small compared with \(T\). The absolutely convergent Fourier series now separate all variables by pure imaginary powers, with total cost \(O(L^2)\) and unchanged magnitude bounds. The polynomial in \((\log d+\log r)/L\) is a finite sum of separated weights, bounded in each coordinate. There are no other coupled cutoffs.

Split the conductors \(f>L^B\) into dyads \(f\asymp F\); fix \(g=d/f\). The factor \(\mu(q)\) separates into \(\mu(d)\mu(r)\) on coprime squarefree pairs. The coprimality \((r,f)=1\) is automatic in \(\overline{\chi^*(r)}\), and \((r,g)=1\) is imposed in the \(r\) coefficients. Similarly impose \((u_1,g)=(v_1,g)=1\) in the product coefficients; the primitive characters kill nonunits modulo \(f\). Squarefree restrictions on \(f\) and \(r\), \((f,g)=1\), and \(D<fg\le2D\) remain exact. After extracting \(1/(YR)\), the \(d\) and \(r\) weights including \(D/d\) and \(R/\phi(r)\) have polylogarithmic bounds. For each frequency and each separated polynomial term, write the three sums as \(A_\chi=\sum a(u_1)\chi^*(u_1)\), \(B_\chi=\sum b_1(v_1)\chi^*(v_1)\), \(C_{\bar\chi}=\sum c(r)\overline{\chi^*(r)}\). At fixed \(g\) the three coefficient sequences are independent of \(f\); extending a sum of squares to all primitive characters with \(f\asymp F\) is thus legitimate.

Apply Cauchy–Schwarz to \(B_\chi\) and the product \(A_\chi C_{\bar\chi}\). For the latter square sum use \(|A_\chi C_{\bar\chi}|=|A_\chi\overline{C_{\bar\chi}}|\), so the multiplicative large sieve sees an ordinary Dirichlet convolution supported up to \(O(UR)\), with squared coefficient sum \(\ll UR L^{O(1)}\). The usual large sieve for primitive characters, with weights \(f/\phi(f)\ge1\), gives

\[
 \sum_{f\asymp F}\sum_{\chi^*}|A_\chi B_\chi C_{\bar\chi}|
 \ll L^{O(1)}\sqrt{(F^2+V)V\,(F^2+UR)UR}.
\]

The coefficient bound is \(L\sqrt F/D\), and there are \(O(D/F)\) possible \(g\). Keep both terms of the first sieve factor: including the normalization, the bound per box and dyad, up to fixed powers of \(L\), is

\[
 \frac{UVR}{YR}\sqrt{\left(1+\frac{F^2}{V}\right)
 \left(\frac1F+\frac{F}{UR}\right)}.
\]

In the expanded square factor, \(1/F\ll L^{-B}\) and \(F/(UR)\ll D^2/(UY)\ll T^{-2\epsilon}\), since \(UY\gg T\). The two mixed terms are \(F/V\ll T^{-23/50}\) and \(F^3/(VUR)\ll D^4/(XY)\ll T^{-1/5}\). Even if one adds \(1/U+1/R\) inside the second parenthesis, those terms save by themselves, and their products with \(F^2/V\) are \(\ll T^{-3/5}\) and \(\ll T^{-3/50}\), respectively, since \(UV\asymp X\), \(V\gg T^{24/25}\), and \(R\gg T^{1/10}\). In particular there is no need to require \(F^2\ll V\). The displayed bound is \(\ll T L^{O(1)}(L^{-B/2}+T^{-\epsilon}+T^{-1/10})\).

The polylogarithmic losses in this estimate, including the box and dyad counts, do not depend on \(B\). Choose \(B\) large enough for \(A\), then the Siegel–Walfisz power large enough for that \(B\). In the power-small terms all divisor-function epsilon losses can be fixed smaller than the available power margins. This proves the claimed block estimate.

## Scope and reproducibility

For \(P=T^\alpha\) the earlier comparison scale is \(T^{(\alpha+3/5)/2}\). The new band reaches past it by a fixed power if \(\alpha<2/5-2\epsilon\) with fixed slack; e.g. for \(P\le T^{.33}\) and \(0<\epsilon<.035\) it covers exponents strictly between \(.465\) and \(.50-\epsilon\). This is a result for the specified dyads, not the entire signed moment. At the endpoint without slack, \(F/(UR)\) need not be small. Even in the abstract partition problem, four exponents \(.40\) force the selected exponent to be \(.40\) if the upper bound remains \(.64\). This does not preclude a stronger number-theoretic estimate. No claim is made at larger \(D\) or at \(d=q\).

`check.py` is an exact stdlib illustration of selected identities, cutoff conventions and exponent inequalities. `check.stdout` is its retained output. The checks do not replace the analytic estimates or constitute a formal verification.
