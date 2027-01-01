# Small-divisor elimination

Write \(L=\log T\), \(Y=T^{3/5}\), \(X=YT\), and \(e(z)=\exp(2\pi iz)\). Using \(\log(T/(2\pi))\) instead of \(L\) in the conclusion or input bound changes only constants. Write \(P(q)=(1-u/(3/5))(1+u)\), \(u=\log q/\log T\), so \(b(q)=\mu(q)P(q)\) for \(q\le Y\) and \(b(q)=0\) for \(q>Y\). For a real array \(A\), put

\[
 S_{\le Z}(A)=\sum_{\substack{Y/2<dr\le Y\;\mathrm{squarefree}\\d\le Z}}
 \frac{\mu(dr)P(dr)}{dr\varphi(r)}
 \sum_{\substack{dr T/(2\pi)<m\le dr T/\pi\\(m,dr)=1}} A(m)\Re e(-m\bar r/d).
\]

Here the phase for \(d=1\) is one. This is precisely the indicated part of the signed sum: on units the primitive projection is \(\sum_{dr=q}\varphi(d)e(-m\bar r/d)\), and for these squarefree \(q\), \(\varphi(d)/\varphi(q)=1/\varphi(r)\). The unit condition is imposed before splitting this projection. In particular the statement does not assert that a single divisor summand of the projection vanishes on nonunits.

**Theorem.** For every \(B\ge0\), one can take \(C=B+20\). If \(A\) is independent of \(q\) and \(|A(m)|\le L^3\tau_3(m)\) on \(X/(4\pi)<m\le X/\pi\), then uniformly over such arrays
\[
 S_{\le \sqrt Y L^{-C}}(A)\ll_B TL^{-B}.
\]
A fixed constant in the coefficient bound multiplies the error by that constant. The same proof bounds the complex sum with \(e(-m\bar r/d)\) and an arbitrary complex array. The assertion therefore applies to the actual signed coefficient after the long-logarithmic-factor reduction, with its stated absolute coefficient bound. We use the classical additive and primitive-character large sieves and Möbius Siegel–Walfisz; the constant is allowed to be ineffective. No other part of the signed sum is estimated here.

## 1. Factor the unit condition without losing the sign

Decompose the range \(1\le d\le Z=\sqrt Y L^{-C}\) into \(D/2<d\le D\), starting at \(D=Z\) and halving until \(1\le D<2\); an empty range contributes zero. There are \(O(L)\) blocks. Fix one, put \(R=Y/D\), and first work with the complex phase. Here \(R/2<r<2R\). Expand the unit indicator by \(\sum_{h\mid(m,d)}\mu(h)\sum_{k\mid(m,r)}\mu(k)\). For fixed \(h,k\), write
\[
 d=hn,\quad r=kv,\quad m=hkj,\qquad D'=D/h,\quad R'=R/k.
\]
Only squarefree, coprime \(h,k\) occur; necessarily \(h\le D\), \(k<2R\). The other conditions are \((n,hk)=(v,hk)=(n,v)=1\), with \(n,v\) squarefree (or retain their Möbius factors to enforce squarefreeness). The sign becomes \(\mu(d)\mu(r)\mu(h)\mu(k)=\mu(n)\mu(v)\). Reduction of the inverse modulo \(n\) and cancellation of \(k\) give \(e(-hkj\overline{kv}/(hn))=e(-j\bar v/n)\); this includes \(n=1\).

For a rectangle \(Q\times M\) in \((q,m)\), let \(w_Q(n,a)\) be zero unless \(D'/2<n\le D'\), \((n,hk)=1\), and \(a\) is a unit modulo \(n\) (the unique class for \(n=1\)). Otherwise set
\[
 w_Q(n,a)=\frac{\mu(n)}{hn\,k\varphi(k)}
 \sum_{\substack{v\equiv a\pmod n,\; (v,hk)=1\\hnkv\in Q}}
 \frac{\mu(v)P(hnkv)}{v^2}\frac{v}{\varphi(v)}.                 \tag{1}
\]
The rectangle contributes exactly \(\sum_{j\in M/(hk)} A(hkj)\sum_{n,a}w_Q(n,a)e(-j\bar a/n)\), where \(j\) ranges over positive integers. The identity \(\varphi(kv)=\varphi(k)\varphi(v)\) is used only on the indicated coprime support. Throughout, \(R'/2<v<2R'\), \(hn>D/2\), and \(DkR'=Y\).

We use the elementary facts \(n/\varphi(n)=\sum_{e\mid n}\mu^2(e)/\varphi(e)\), \(\varphi(n)\gg_\epsilon n^{1-\epsilon}\), \(\tau_3(n)\ll_\epsilon n^\epsilon\), \(\sum_{e\le z}1/\varphi(e)\ll\log(2z)\) and \(n/\varphi(n)\ll\log(2n)\). The two power bounds follow prime by prime, absorbing the finitely many small-prime constants (for \(\tau_3(p^a)\), the factor is \(\binom{a+2}{2}\)). For the reciprocal-totient sum, insert the displayed divisor identity and use \(\sum_e1/(e\varphi(e))<\infty\); this sum bound in turn bounds the divisor identity pointwise. We use power bounds to obtain convergent sums or explicit power-saving tails, not to absorb a loss in the main estimate.

## 2. Partition the two sharp triangles exactly

Put \(\alpha=T/(2\pi)\), \(a_0=Y/2\), \(b_0=Y\). Since \(2\alpha a_0=\alpha b_0\), the original region is the union of the upper triangle \(2\alpha a_0<m\le2\alpha q\) and the lower triangle \(\alpha q<m\le\alpha b_0\), both on \((a_0,b_0]\). There is no common core to estimate. On a parent interval \((a,b]\) with midpoint \(c\), the upper triangle has the exact rectangle \((c,b]\times(2\alpha a,2\alpha c]\) and the two upper child triangles. The lower triangle has the rectangle \((a,c]\times(\alpha c,\alpha b]\) and the two lower child triangles. Child triangles always use their own parent endpoints. All intervals are open on the left and closed on the right, including at the shared boundary between orientations.

At level \(J=2^i\) the parent intervals partition \((a_0,b_0]\) and have width \(Y/(2J)\). For each orientation separately, there are at most \(J\) emitted rectangles, with disjoint \(Q\)'s and disjoint \(M\)'s, widths \(|Q|\ll Y/J\), \(|M|\ll X/J\). Stop at the first level with parent width strictly less than one. Discard empty integer \(q\) parents; for each other parent use the singleton integer \(q_0\) as \(Q\), and take its exact remaining \(m\) interval (e.g. \((2\alpha a,2\alpha q_0]\) for the upper triangle). The same disjointness and width bounds hold, with a singleton of width zero. All these assertions hold for real \(Y,T\) and exact equality at cut points; the partition is of the lattice pairs that are actually summed. There are \(O(L)\) levels. Below, a level always means one orientation at one level.

## 3. Large sieve and trivial bounds at a level

The reduced fractions \(\bar a/n\), \(n\le D'\), have circular spacing at least \(D'^{-2}\). The dual additive large sieve and Cauchy over \(j\) and then rectangles give, for any of the weights used below,
\[
 |\text{level}(h,k)|\ll L^7\tau_3(hk)\frac{X}{hk}
 \sqrt{J^{-1}+\eta}\left(\sum_Q\|w_Q\|_2^2\right)^{1/2},\qquad
 \eta=\frac{D'^2hk}{X}\le\frac{2D}{hT}\ll T^{-7/10}.             \tag{2}
\]
Here \(\|\cdot\|_2\) is over \((n,a)\). Indeed, each sieve factor is at most a constant times \(D'^2+X/(Jhk)\); the integer interval cardinality adds at most one, absorbed by \(D'^2\ge1\). Disjoint \(M\)'s let us use \(\sum_{j\le X/(hk)}|A(hkj)|^2\ll L^{14}\tau_3(hk)^2 X/(hk)\) once. This follows by submultiplicativity of \(\tau_3\), \(\tau_3(j)^2\le\tau_9(j)\) (at each prime, every pair of triple margins of the same total is realized by a nonnegative \(3\times3\) integer matrix), and \(\sum_{j\le z}\tau_9(j)\le z(1+\log z)^8\) for \(z\ge1\), by summing the first eight factors harmonically. The bound for \(\eta\) uses \(k<2R\). This does not require \(D'\le R'\).

Set \(\delta=D'/R'=kD/(hR)\), \(W=1/(Y\varphi(k))\). The absolute weight on a single \(v\) is \(\ll LW/R'\) by (1). For a given \((Q,n,a)\), its number of \(v\)'s is \(\ll R'/(JD')+1\): \(hnkv\in Q\) is an interval of length \(\ll R'/J\) in \(v\), including in the singleton case. The total number of \((n,v)\)'s at the level is \(O(D'R')\) by disjointness of the \(Q\)'s (if the set is nonempty then \(D'\ge1,R'>1/2\)). Bounding a square by maximum times total gives
\[
 \sum_Q\|w_Q\|_2^2\ll L^2 W^2(J^{-1}+\delta).                   \tag{3}
\]
There is a useful tail version. Expand \(v/\varphi(v)=\sum_{e\mid v}\mu^2(e)/\varphi(e)\), and write \(w_Q^{>E}\) for the terms with \(e>E\). In the majorant, before multiplication by \(O(W/R')\), the maximum cell mass is still \(O(L(R'/(JD')+1))\); the total cell mass is now
\[
 \ll D'\sum_{e>E}\frac{\lfloor2R'/e\rfloor}{\varphi(e)}
 \ll D'R'E^{-1/2}.
\]
Use \(\varphi(e)\gg e^{1/2}\) in the latter inequality. Thus (3) for \(w_Q^{>E}\) has an extra \(E^{-1/2}\) on the right (we may keep \(L^2\)). This uses no pointwise smallness of the divisor tail.

## 4. Maximal residue mean square for Möbius

For fixed \(A_0>0\), \(T^{1/20}\le x\le T^2\), \(1\le U\le T\), and positive integer \(g\le T\), we claim
\[
 \sum_{n\le U}\max_{0\le y\le x}\sum_{a\bmod n}^{*}
 \left|\sum_{\substack{s\le y,\; s\equiv a\pmod n\\(s,g)=1}}\mu(s)\right|^2
 \ll_{A_0} x^2 L^{-2A_0}+UxL^4.                              \tag{4}
\]
Orthogonality gives a sum over characters divided by \(\varphi(n)\), and moving the maximum inside the character sum only increases it. If \(n=f\ell\) and \(\chi\) is induced by primitive \(\chi^*\) modulo \(f\), then the restriction becomes \((s,g\ell)=1\) in the sum twisted by \(\chi^*\). A prime of \(n\) not already handled by the zeros of \(\chi^*\) divides \(\ell\). Also \(\varphi(f\ell)\ge\varphi(f)\varphi(\ell)\). Thus we may sum over \(\ell\le U\) with weight \(1/\varphi(\ell)\) and then over primitive characters of \(f\le U/\ell\) with weight \(1/\varphi(f)\).

Take \(F_0=L^{2A_0+10}\). For each fixed \(\ell\), apply the multiplicative large sieve on each dyad \(F<f\le2F\) with \(f>F_0\) to \(\mu(s)1_{(s,g\ell)=1}\). Its maximal-prefix version costs \(O(L^2)\): pad to the next power of two, express every prefix as a union of at most \(O(L)\) binary blocks, use Cauchy, and bound the sum of all block squares by the large sieve, at each depth separately. The coefficient energies at a depth sum to at most \(x\). Passing from the sieve weight \(f/\varphi(f)\) to \(1/\varphi(f)\) gains \(1/F\). The resulting bound is \(O(L^2 x(x/F+F))\); summing the geometric sizes and then \(\ell\) gives \(O(L^3x^2/F_0+UxL^2)\) by \(\sum_\ell 1/(\ell\varphi(\ell))<\infty\).

For \(f\le F_0\), let \(g'=g\ell\le T^2\). The identity \(\mu 1_{(\cdot,g')=1}=1_{n\mid g'^\infty}*\mu\) follows on prime powers; the indicator allows all integers whose prime divisors divide \(g'\). By complete multiplicativity the twisted sum equals \(\sum_{b\mid g'^\infty}\chi^*(b)\sum_{s\le y/b}\mu(s)\chi^*(s)\). For \(b\le\sqrt x\) the inner sum is \(O_{M,A_0}((x/b)L^{-M})\), uniformly for \(y\le x\). In detail, the classical Möbius form of Siegel–Walfisz is \(\sum_{s\le t}\mu(s)\chi(s)\ll_{H,M} t(\log t)^{-M}\) for \(\operatorname{mod}(\chi)\le(\log t)^H\), including the conductor-one character. With \(z=x/b\ge T^{1/40}\), apply it for \(t=y/b\ge\sqrt z\) with \(H>2A_0+10\) and sufficiently large \(T\); for \(t<\sqrt z\), use the trivial \(\sqrt z\) bound. Hence the small-\(b\) cost is \(O_{M,A_0}(xL^{1-M})\), since \(\sum_{b\mid g'^\infty} b^{-1}=g'/\varphi(g')\ll L\).

For \(b>\sqrt x\), the trivial inner bound and Rankin give a cost \(\le x\,x^{-1/4}\prod_{p\mid g'}(1-p^{-1/2})^{-1}\). For every \(\epsilon>0\) this product is \(\ll_\epsilon (g')^\epsilon\): for all sufficiently large primes its factor is at most \(p^\epsilon\), and the smaller primes have a fixed total factor. For example \(\epsilon=1/400\) gives \(x^{-1/4}(g')^\epsilon\le T^{-3/400}\). This power saving is used only here and is uniform even when \(g'\) grows polynomially. The sum of the weights of these small primitive conductors is \(O(F_0 L)\) (there are at most \(\varphi(f)\) characters of conductor \(f\)). Taking \(M=2A_0+12\) bounds their contribution by \(O_{A_0}(x^2L^{-2A_0})\); the power tail is smaller than every fixed log power. This proves (4).

## 5. Main weights on one rectangle

Take \(k\le K=T^{3/100}\), \(e\le E=T^{3/100}\). For fixed \(e\) write \(v=es\). Its term vanishes unless \((e,hk)=(e,n)=1\) and \(e\) is squarefree; use \(\mu(v)=\mu(e)\mu(s)\) with \((s,e)=1\). The inner progression is \(s\equiv a\bar e\pmod n\), \((s,hke)=1\). For fixed \(n\), its interval is cut sharply by \(hnkes\in Q\), with \(x/4<s\le x\) for \(x=2R'/e\). We have \(T^{1/20}\le x\le T^2\) and \(g=hke\le T\) for sufficiently large \(T\), since \(R\ge T^{3/10}\) and \(h\le T^{3/10}\). In (1), the smooth weight \(P(hnkes)/s^2\) on this interval has supremum and total variation \(O(x^{-2})\), by differentiation on the shell \(Y/2<hnkes\le Y\). The factor \(1/e^2\) from \(1/v^2\) is outside the partial summation.

Perform summation by parts in the vector over \(a\) for each \(n\). Each sharp endpoint is bounded by the maximum of the prefix vector norm, not by an endpoint saving. An inclusive lower endpoint, if needed, uses the prefix just before it. This also handles a singleton \(Q\). Multiplication by \(\bar e\) permutes the unit classes. Taking the square sum over \(n\le D'\), using (4) and \(hn>D/2\), the \(e\)-term has norm
\[
 \ll_{A_0}\frac{x L^{-A_0}+L^2\sqrt{D'x}}{Dk\varphi(k)\,e^2x^2\varphi(e)}.
\]
The bounds hold for endpoints depending arbitrarily on \(n\) because the maximum in (4) is taken separately for each modulus. By Minkowski over \(e\), using \(e^2x^2=4R'^2\), \(DkR'=Y\), and convergence of \(\sum_e1/(e\varphi(e))\), \(\sum_e1/(\sqrt e\varphi(e))\), we get
\[
 \|w_Q^{\le E}\|_2\ll_{A_0} W\big(L^{-A_0}+L^2\sqrt\delta\big).     \tag{5}
\]
In particular there is no factor \(\sqrt{KE}\) from the diagonal term, and no modulus-dependent Euler-product loss in the log-saving term.

## 6. Loss ledger and conclusion

Put \(J_*=L^{2B+40}\), \(A_0=B+20\). Inserting \(W\) into (2) gives the common prefactor \(TL^7\tau_3(hk)/(hk\varphi(k))\). We use
\[
 \sum_{h\le D}\frac{\tau_3(h)}h\ll L^3,\qquad
 \sum_k\frac{\tau_3(k)(1+\sqrt k)}{k\varphi(k)}\ll1,\qquad
 \sum_{k>K}\frac{\tau_3(k)(1+\sqrt k)}{k\varphi(k)}\ll K^{-1/4}.
\]
The first follows from three harmonic sums, and the last two from the above elementary power bounds with \(\epsilon=1/8\), giving a summand \(O(k^{-5/4})\); \(\tau_3(hk)\le\tau_3(h)\tau_3(k)\).

* **Fine levels \(J\ge J_*\):** use (3) and \(\sqrt{J^{-1}+\eta}\ll J_*^{-1/2}+T^{-7/20}\). The factor \(\sqrt{J^{-1}+\delta}\le 1+\sqrt k\) since \(D/R\le1\).
* **Coarse levels \(J<J_*\), discarded weights:** for \(k>K\), use (3) and the \(k\)-tail sum. For \(k\le K\) and \(e>E\), use the tail version of (3) and gain \(E^{-1/4}\) in norm. The factor \(\sqrt{J^{-1}+\eta}\) is bounded in both cases.
* **Coarse levels, main weights:** there are at most \(J\) rectangles; insert (5) into (2) and use \(\sqrt{J}\sqrt{J^{-1}+\eta}\ll_B1\) because \(J<J_*\). Use \(\sqrt\delta\le\sqrt k\sqrt{D/R}\), where \(\sqrt{D/R}=D/\sqrt Y\le L^{-C}\).

There are \(O(L^2)\) block-level pairs in total, counting both orientations. For the trivial estimates the prefactor exponent is at most \(7+1+3+2=13\): respectively the coefficient norm, the trivial weight norm, the \(h\)-sum, and the block-level count. For the main estimate the corresponding exponent is \(12\) before the explicit \(L^2\) of (5). In particular all contributions are bounded by
\[
 \ll_B TL^{13}\big(J_*^{-1/2}+T^{-7/20}+K^{-1/4}+E^{-1/4}
                 +L^{-A_0}+L^{2-C}\big)\ll_B TL^{-B}.
\]
This proves the claim all the way up to the stated logarithmically recessed square-root cutoff, without weakening either real moving endpoint. It makes no claim for the remaining divisor range.

### Replay

Run `./check.py` in this directory. The checker exhausts small exact-rational endpoint cases for the partition, checks the modular phase/sign identity on small squarefree products, and checks the numerical exponent margins. It is not a test of the classical analytic inputs or of the asymptotic estimate. Raw stdout and the run receipt are included.
