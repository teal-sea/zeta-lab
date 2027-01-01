# The signed prime pair up to exponent 11/20

## Corollary

Let $T\to\infty$ be real, $L=\log T$, $\ell=\log(T/(2\pi))$, $Y=T^{3/5}$, $X=YT$, and $b(q)=\mu(q)(1-5u/3)(1+u)$ with $u=\log q/L$. For squarefree $q=dr\in(Y/2,Y]$ write
\[
K_d(a)=\cos(2\pi a/d)-\mu(d)/\varphi(d)\quad ((a,d)=1),
\]
extended by zero on nonunits, with $K_1=0$. Consider the actual [signed prime pair](../SCOPE.md): $p,s$ prime, $T^{3/10}<p\le T^{1/2}$, $(ps,q)=1$, and $qT/(2\pi)<ps\le qT/\pi$, with summand
\[
-\ell\,\frac{b(q)}{q\varphi(r)}\log p\log s\,K_d(ps\bar r),
\]
where $\bar r$ is the inverse modulo $d$. There is no factor of two and no second-moment term.

For every fixed $A>0$ the sum restricted to $T^{11/25}<d\le Z$ is $O_A(TL^{-A})$ uniformly for $Z\le T^{11/20}L^{-C(A)}$, where **$C(A)=A+220$** suffices. For fixed $\epsilon>0$ it is also $O_{A,\epsilon}(TL^{-A})$ uniformly for $Z\le T^{11/20-\epsilon}$. An inverted range is empty. The same bounds hold for a single dyadic $p,d$ block with an additional $d$-only truncation to this range, and for the sum of absolute values of those **block sums**. Constants may be ineffective. These statements do not allow arbitrary subsets of triples in the large-$d$ band.

For the *whole* sum with $d\le Z$ under either cutoff the resulting bound is $O(TL^{5/2})+O_{A,\epsilon}(TL^{-A})$ (omit $\epsilon$ for the log cutoff), hence $o(T\ell^3)$. Indeed take the subset $d\le\min(Z,T^{11/25})$ in the [transition theorem](../transition/README.md) with its parameter $B_*=1$: $\sqrt{pY}>T^{9/20}>T^{11/25}$. Its absolute triple estimate is uniform over this subset. The two ranges meet once at the real cutoff, with no overlap, and only the upper range is claimed to have arbitrary inverse-log savings. No conclusion about the rest of the signed residual or a simple-zero percentage follows.

## Proof of the upper-range estimate

**Block and conductors.** Partition $p$ and $d$ into real dyads $(P,2P]$ and $(D,2D]$ starting at $T^{3/10}$ and $T^{11/25}$, keeping the endpoints of the original ranges as individual masks. There are $O(L^2)$ block pairs; in the nonempty upper blocks $D\le Z$. Put $R=Y/D$ and $N=X/P$. Then $R/4<r\le R$ and $s\asymp N$. Uniformly for large $T$, $p>r$ and $s>Y$, so the original unit condition outside $d$ is automatic; the kernel still kills $p\mid d$. On the whole $d,r$ rectangle, $q\asymp Y$, $|b(q)|\ll1$ and the sum of absolute outer weights excluding $\ell$ is $\ll LD/Y$. Here $n/\varphi(n)\ll\log(2n)$: the product of $(1+1/p)$ over $p\mid n$ is at most the harmonic sum up to $n$, and the product of $(1-1/p^2)^{-1}$ is bounded.

On units expand $K_d(a)=\sum_\chi c_d(\chi)\chi(a)$, with the extensions off units agreeing. The principal coefficient vanishes by the Ramanujan sum, and odd characters vanish by symmetry. For an even nonprincipal character of primitive conductor $f$, write $d=fg$, $(f,g)=1$. CRT and the Gauss sum give
\[
c_d(\chi)=\mu(g)\overline{\chi^*(g)}\,\tau(\overline{\chi^*})/\varphi(d),\qquad
\chi(n)=\chi^*(n)1_{(n,g)=1}.
\]
In fact the even cosine coefficient is that of $e(a/d)$; in the CRT expression the change of variable mod $f$ yields $\overline{\chi^*(g)}$, and the mod-$g$ sum is $\mu(g)$. Thus $|c_d(\chi)|\ll L\sqrt f/D$. Fix a log-power split $f\le L^B$. There are $O(L^{2B})$ such modes per $d$ and their total coefficient mass is $\ll L^{1+5B/2}/D$. At fixed $d,r,p$ the sharp $s$ interval has endpoints $\asymp N$, and $s>d$ on its support. Siegel–Walfisz at both endpoints, summed over residues against the nonprincipal character (absorb $\varphi(f)$ with a larger log power), gives $O_{B,H}(NL^{-H})$ for any $H$. This costs $O_{B,H}(TL^{4+5B/2-H})$ per block, or $O_{B,H}(TL^{6+5B/2-H})$ overall. The low-conductor contribution here is still over primes.

**Higher prime powers.** Write $K_>=K_d-K_{\le L^B}$. The small-mode mass bound and $D\ge T^{11/25}$ give $|K_>|\ll_B 1$, not a factor growing like $L^{2B}$. Replace $(\log s)1_{s\,\mathrm{prime}}$ by $\Lambda(s)$ only with $K_>$, omitting $(s,r)=1$ on the enlarged sum. Original primes are unaffected. Every added power, including one with base dividing $r$, is charged: there are $O(\sqrt N L)$ such powers and $\Lambda(s)\ll L$. With the outer weight, $\ell$, and the trivial $p$ sum $O(PL)$, the per-block error is
\[
\ll_B (D/Y)P\sqrt N L^5\ll_B T\rho L^5,\qquad \rho=D/T^{11/20}.
\]
The last bound uses $P\le T^{1/2}$, so $P\sqrt{X/P}\le T^{21/20}$. Thus the total costs $O_B(T^{1-\epsilon}L^7)$ in the power case and $O_B(TL^{7-C(A)})$ in the log-trimmed case. The $g$-unit masks in the enlarged sum are enforced by the kernel, not by an extra $r$-dependent restriction.

**Convolution and boxes.** With $z=T^{1/4}$, let $E=\delta-\mu_{\le z}*1$ in the Dirichlet convolution algebra. $E(n)=0$ for $n\le z$, hence $E^{*6}(n)=0$ for $n\le z^6$. Expanding $(\delta-E^{*6})*\Lambda$ and using $1*\Lambda=\log$ gives exactly
\[
\Lambda(s)=\sum_{j=1}^6(-1)^{j-1}{6\choose j}
(\mu_{\le z}^{*j}*1^{*(j-1)}*\log)(s)\qquad(s\le z^6).
\]
The original window has $s\ll T^{13/10}<z^6$. Dyadically box the at most 12 variables of this identity, starting with $[1,2)$, leaving $p$ in its existing dyad. Retain boxes meeting the original windows. For nominal lengths $H_i$ (including $P$) the product is $\asymp X$, since every coordinate is within a factor two of its nominal length. There are $O(L^{13})$ boxes including the bounded number of convolution terms, a deliberately rounded bound. All masks so far except the two original windows and coprimality are individual: truncated Möbius, the prime support and restrictions on $p$, the truncation in $d$, and box endpoints. Write $h_i=(8/5)\log H_i/\log(\prod_i H_i)$. These exponents sum to $8/5$; any subproduct of nominal lengths is comparable with $T$ to the corresponding sum of $h_i$, with absolute constants (all $h_i\ge0$ and their sum is bounded).

**Long smooth variable (Type I).** If some $h_i>16/25$, it is a single $1$ or $\log$ variable: the prime and truncated Möbius lengths are too short even after the bounded log normalization. Denote the long variable by $v$, $H\gg T^{16/25}$, with complement $m$ of size $M\asymp X/H\ll T^{24/25}$. At fixed eligible $d,r$, the sharp $v$ support for each $m$ is an interval. After partial summation for $\log v$, bound all its unweighted prefixes with a factor $O(L)$. For $(m,d)=1$ write $a=m\bar r$. In the exponential sum over units use $v=hw$, $h\mid d$, by inclusion–exclusion. The $h=d$ main term is $\mu(d)$ times interval length divided by $d$, canceled by the constant offset because $\sum_{h\mid d}\mu(h)/h=\varphi(d)/d$. Counting errors are $O(\tau(d))$. For each $k=d/h>1$, the geometric-sum bound $O(1/\|a/k\|)$ is uniform over the prefixes; summing over $m\asymp M$ costs $O((M+k)\log(2k))$ by counting at most $O(1+M/k)$ in each residue. The cosine is bounded by the exponential argument with the same real offset. Complement coefficients are $O(L^2\tau_{13}(m))$. To remove $K_{\le L^B}$, use the unweighted induced-character interval bound $O(f\tau(g))$, by inclusion–exclusion on $g$ and complete-period cancellation modulo $f$, and multiply by the low-mode mass above. Altogether the cost at fixed $d,r$ is $O_{B,\eta}((M+D)T^\eta)$ for any $\eta>0$. After the outer weights, the exponents before $T^\eta$ and logs are at most $11/20-3/5+24/25=91/100$ and $2(11/20)-3/5=1/2$, respectively. This is power-small even after all boxes and blocks.

**Grouping and sharp windows.** Otherwise every $h_i\le16/25$. Take a single factor if some $h_i\in[1/2,16/25]$; if none, accumulate factors in order until the total first reaches $1/2$. This must occur since the full total is $8/5$, and the last addition is strictly less than $1/2$, so the selected sum is strictly less than $1$. Denote the selected and complementary products by $u_1,v_1$ and their lengths by $U,V$. Then $U\gg T^{1/2}$, $V\gg T^{3/5}$ and $UV\asymp X$. Selection is by box, not by tuple.

In each retained box $x=\log(ps/(drT))$ and $y=\log(dr/Y)$ range over fixed bounded intervals. Embed both tests in fixed circles with a margin to avoid wrapping. In the $q$-test replace both real endpoints $a=Y/2,Y$ by $\lfloor a\rfloor+1/2$ *before* taking logs. This keeps the same lower-exclusive, upper-inclusive integer test regardless of the fractional parts. Smooth each arc indicator by a nonnegative smooth unit-mass bump of width $T^{-10}$. Away from boundary strips the tests are unchanged; in the $q$-test the strips contain no integer $dr$. At fixed $q$ the $ps$-test can change at at most one integer product per endpoint, since the width in product units is $O(XT^{-10})$. Charge these changes, including exact equality at either real endpoint, against $K_>$ **before** the conductor sieve. For each such product the number of ordered factor tuples is $O_\eta(T^{\eta/2})$ after decreasing the divisor-bound exponent as needed; the at most two log factors and the outer weights give a total $O_{B,\eta}((D/Y)T^\eta)$ per box. This is power-small after summation. No approximation to an individual equality test is asserted.

The Fourier absolute sum of each smoothed test is $O(L)$: its step coefficients are $O((1+|k|)^{-1})$ and the rescaled bump decays rapidly beyond $|k|\gg T^{10}$. The resulting pure imaginary powers are separated by variable, including $d,r$, so they do not increase coefficient magnitudes. Expand $(1-5u/3)(1+u)$ as finitely many separated terms in $\log d/L,\log r/L$; these weights are uniformly bounded on the rectangle.

**Masks and the two-polynomial large sieve.** Take a conductor dyad $F\le f<2F$ with $f>L^B$ (so $F\gg L^B$ and $F\ll D$), and fix $g=d/f$. In the outer coefficients extract $1/(YR)$ using
\[
\frac{1}{dr\varphi(r)}=\frac{1}{YR}\frac Dd\frac Rr\frac R{\varphi(r)}.
\]
Since $q$ is squarefree, impose squarefreeness on $d=fg$ and $r$, and $(d,r)=1$, and use $\mu(q)=\mu(d)\mu(r)$. Squarefreeness of $d$ includes $(f,g)=1$. Impose $(r,g)=(u_1,g)=(v_1,g)=1$ in the individual coefficients; the primitive characters kill nonunits mod $f$, including $(r,f)>1$. Thus $(d,r)=1$ is exact wherever the character product is nonzero. Evenness, conductor, squarefreeness in $d$, the $d$-window and the $d$ coefficient can all be retained as restrictions/weights outside the three polynomials. With a fixed Fourier frequency, separated polynomial term and $g$, these are
\[
A_\chi=\sum_u a(u)\chi^*(u),\quad B_\chi=\sum_v b_1(v)\chi^*(v),\quad C_{\bar\chi}=\sum_r c(r)\overline{\chi^*(r)}.
\]
Their coefficients are independent of $f$. In particular the $d$-dependent frequency and factors need not be put into any of the three polynomials. Here $|a(n)|,|b_1(n)|\ll L^2\tau_{13}(n)$ and $|c(r)|\ll L$, even with the masks and phases.

Use Cauchy–Schwarz on $B_\chi$ and $A_\chi C_{\bar\chi}$. In its square sum the latter has the same modulus as $A_\chi\overline{C_{\bar\chi}}$, which is the character polynomial of $a*\bar c$, with support up to $O(UR)$ and $|(a*\bar c)(n)|\ll L^3\tau_{14}(n)$. This conjugates the **coefficients** of $c$ as well as turning its character into $\chi^*$; it does not change the character product in the original signed sum. For fixed $k$, $\tau_k(n)^2\le\tau_{k^2}(n)$ (at each prime choose a nonnegative matrix with the two ordered allocations as margins), and $\sum_{n\le W}\tau_j(n)\le W(1+\log W)^{j-1}$. The two square coefficient sums are $O(VL^{172})$ and $O(URL^{201})$. The classical multiplicative large sieve for primitive characters, with weights $f/\varphi(f)\ge1$, extends both nonnegative sums to all primitive characters in the dyad and gives
\[
\sum_{f\asymp F}\sum_{\chi^*}|A_\chi B_\chi C_{\bar\chi}|
\ll L^{187}\sqrt{(F^2+V)V(F^2+UR)UR}.
\]
There are $O(D/F)$ possible $g$; for each use $|c_d(\chi)|\ll L\sqrt F/D$. With $1/(YR)$ this gives precisely the stronger [regroup factor](../regroup/README.md#remaining-boxes-partition-exact-windows-and-sieve), multiplied by $UV/Y\asymp T$ and the accounted logs:
\[
\sqrt{(1+F^2/V)(1/F+F/(UR))}.
\]
Expand its square. The four terms satisfy
\[
1/F\ll L^{-B},\quad F/(UR)\ll D^2/(UY)\ll\rho^2,\quad
F/V\ll T^{-1/20},\quad F^3/(VUR)\ll D^4/(XY)=\rho^4.
\]
In the power range the second and fourth terms are $O(T^{-2\epsilon})$ and $O(T^{-4\epsilon})$. There is no condition $F^2\ll V$.

**Log budget.** The exponent from Cauchy–Schwarz is at most 187, the Gauss bound adds 1, $|\ell|$ adds 1, the two Fourier absolute sums add 2, the boxes add at most 13, the conductor dyads add 1, and all $p,d$ blocks add 2 (sum: 207). Thus the total from this sieve is $\ll T L^{210}(L^{-B/2}+\rho_*+T^{-1/40}+\rho_*^2)$ with $\rho_*=Z/T^{11/20}\le1$. This bound is for the sum of absolute **block sums**, with each block bounded after taking its signed sum. Its log exponent is independent of $B$. For example take $B=2(A+220)$ and $H=A+8+5B/2$. The long-variable and boundary errors are power-small with, e.g., $\eta=1/100$; finite log losses there do not consume their margins. The earlier prime-power error is as displayed, so the stated power cutoff and $C(A)=A+220$ both suffice. This proves the claimed upper-band estimate and the join.

## Adverse check and evidence

In the top-conductor regime $F\asymp D$ the positive mixed term $F^3/(VUR)$ is comparable to $D^4/(XY)$ because $UV\asymp X$ and $R=Y/D$. No regrouping changes this product. At $D\asymp T^{11/20}$ this term does not supply a saving, and at $D=T^{11/20+\delta}$ it grows like $T^{4\delta}$. This is a limitation of this **particular sieve majorant** for top conductors, not a lower bound for the signed sum, a claim of sharpness of the sieve, or an impossibility assertion.

[Exact checks](check.py) and [raw stdout](check.stdout) check finite algebra, mask/endpoint cases and the exponent/log ledger. They do not prove the classical analytic inputs or test an asymptotic numerically.
