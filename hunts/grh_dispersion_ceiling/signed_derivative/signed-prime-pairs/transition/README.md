# The signed prime-pair transition range

Put $L=\log T$, $Y=T^{3/5}$, $X=YT$, and $e(x)=\exp(2\pi i x)$. For squarefree $Y/2<q=dr\le Y$, let
\[
u=\frac{\log q}{L},\qquad b(q)=\mu(q)(1-u/(3/5))(1+u),\qquad I_q=(qT/(2\pi),qT/\pi].
\]
Take primes $T^{3/10}<p\le T^{1/2}$ and $s$ prime. For any cutoff factor $B=B(T)>0$, let $S_B$ be the sum, over eligible $p,d,r$ with $d\le\sqrt{pY}B$, of
\[
-\log(T/(2\pi))\frac{b(q)\log p}{q\varphi(r)}
\sum_{\substack{s\ \mathrm{prime},\ ps\in I_q\\(ps,q)=1}}
\log s\left[\cos\left(2\pi\frac{ps\bar r}{d}\right)-\frac{\mu(d)}{\varphi(d)}\right],
\]
where $\bar r$ is the inverse modulo $d$. For $d=1$ the bracket is identically zero. With $B_*:=\max(1,B)$, the bound is
\[
\boxed{|S_B|\ll T\bigl(L^{5/2}+L^2B_*+LB_*^2\bigr).}
\]
The constant is uniform in $B$ and in any subset of the eligible triples. One can also replace each sharp $s$ interval in a dyadic $p$ block by an arbitrary subinterval of the common window below, independently for each triple. In fact the proof bounds the sum of absolute values of the displayed triple contributions. For $B=L^a$, any fixed $a<1$, this is $o(TL^3)$; for $a\ge0$ the displayed bound is $O(T(L^{5/2}+L^{2+a}+L^{1+2a}))$, and for $a<0$ it is $O(TL^{5/2})$. More generally $B=L/h(T)$ with any $h(T)>0$ tending to infinity is allowed. The bound relative to $TL^3$ is then $O(L^{-1/2}+h(T)^{-1}+h(T)^{-2})$.

## Sharp intervals and reduced fractions

Work in a dyadic $p$ block $P<p\le2P$, intersected with the specified prime band, and put $N=X/P$. In a nonempty block $T^{3/10}/2<P\le T^{1/2}$. The exact condition on $s$ is membership in $(qT/(2\pi p),qT/(\pi p)]$, a subinterval of $J=(N/(8\pi),N/\pi]$. Its lower bound exceeds $Y$ for all sufficiently large $T$, uniformly in $P$. Thus $(ps,q)=1$ is precisely $(p,dr)=1$ on this support. Keep that restriction throughout. Since $q$ is squarefree, $(d,r)=1$; for $d>1$ the fraction $\alpha=(p\bar r\bmod d)/d$ is reduced and nonzero. Put
\[
w(p,d,r)=\frac{|b(q)|\log p}{q\varphi(r)},\quad
W(\alpha)=\sum_{(p,d,r)\mapsto\alpha}w(p,d,r),\qquad
M(\alpha)=\max_{I\subseteq J\ \text{interval}}\left|\sum_{s\ \mathrm{prime}\in I}\log s\,e(s\alpha)\right|.
\]
The grouped weights are nonnegative; different triples at the same frequency do not have to use the same interval. The cosine part, even in the sum of absolute triple contributions, is at most
\[
\big|\log(T/(2\pi))\big|\left(\sum_\alpha W(\alpha)^2\right)^{1/2}\left(\sum_\alpha M(\alpha)^2\right)^{1/2}.
\]
No endpoints are moved and no prime sum is approximated.

## Collision energy

For $D<d\le2D$ put $R=Y/D$; then $R/4<r\le R$. Two pairs at the same $d$ and frequency satisfy $pr'-p'r=jd$ with $|j|\le 2PR/d$. Fix one pair $(p,r)$ of the class. For each $j$, the equation fixes $p'\bmod p$ since $(p,r)=1$, and $P<p'\le2P$ contains at most one integer in that residue class because $p>P$. Then $r'$ is fixed; in particular $j=0$ gives only the original pair. Hence the class size is $\ll 1+PR/D$. This argument uses the actual coprimality, not a density hypothesis about prime ratios in progressions.

The taper is essential here: $1-u/(3/5)=\log(Y/q)/\log Y\ll L^{-1}$ and $1+u=O(1)$. Since $\log p=O(L)$,
\[
w(p,d,r)\ll\frac{r/\varphi(r)}{YR}.
\]
We use $\sum_{r\le R}(r/\varphi(r))^2\ll R$. Indeed $(n/\varphi(n))^2=\sum_{k\mid n}g(k)$, with $g$ supported on squarefree $k$ and multiplicative there, $g(\ell)=(1-1/\ell)^{-2}-1=O(1/\ell)$ for primes $\ell$. Thus $\sum_k g(k)/k<\infty$ by its Euler product. Chebyshev's bound $\sum_{p\le x}\log p\ll x$ gives $O(P/L)$ primes in the block. Cauchy within each class, then summation, gives
\[
\sum_{D<d\le2D}\sum_{(a,d)=1}W(a/d)^2
\ll (1+PR/D)\,D\frac{P}{L}\frac{R}{Y^2R^2}
=\frac{P^2}{Y^2L}\left(1+\frac{D^2}{PY}\right).
\]
The $P/L$ density gain and the collision factor are used separately. Different reduced denominators give distinct fractions, so energies for disjoint denominator blocks add exactly.

## Maximal additive sampling without a logarithmic loss

For any integer length $n\ge1$, let $F_k(x)=\sum_{m\le k}c_m e(mx)$ for $0\le k\le n$, with positive integer indices $m$. Let $A=\max_k|F_k|$ and $H=\max_k|F'_k|$. The classical $L^2$ Carleson–Hunt inequality gives $\|A\|_2^2\ll\sum_m|c_m|^2$ on the unit circle. Applied to the sequence $2\pi i m c_m$, it gives $\|H\|_2^2\ll n^2\sum_m|c_m|^2$. The positive-frequency prefix form used here follows by taking the negative Fourier coefficients to be zero in the symmetric-partial-sum theorem. References: L. Carleson, *On convergence and growth of partial sums of Fourier series*, Acta Math. **116** (1966), 135–157; R. A. Hunt, *On the convergence of Fourier series*, in *Orthogonal Expansions and Their Continuous Analogues* (1968), 235–255, for the extension to $1<p<\infty$.

If the sample points $x_j$ are $\delta$-separated on the circle, choose disjoint arcs $E_j$ of length $\delta$ centered at them (endpoints of arcs may touch). For each $j$ choose $k$ maximizing $|F_k(x_j)|$. Integrating the fundamental theorem of calculus for $|F_k|^2$ from each point of $E_j$ to $x_j$, and averaging, gives
\[
A(x_j)^2\le\delta^{-1}\int_{E_j} A^2+2\int_{E_j}AH.
\]
Summing and applying integral Cauchy–Schwarz bounds the sum by $O((\delta^{-1}+n)\sum_m|c_m|^2)$. This uses the fixed maximizing index at the sample, not differentiation of a maximum. An arbitrary interval sum is a difference of two prefixes and has modulus at most $2A$. Distinct reduced fractions with $d\le Q$ are $Q^{-2}$-separated, also across the wrap by the integer cross-product bound. With $n=\lceil N/\pi\rceil$, $c_m=1_{m\in J,\ m\ \mathrm{prime}}\log m$, Chebyshev gives $\sum_m|c_m|^2\ll NL$. Consequently all reduced fractions up to $Q$ satisfy
\[
\sum_{d\le Q}\sum_{(a,d)=1} M(a/d)^2\ll (N+Q^2)NL.
\]

## Summation to the endpoint

Split each $P$ block at $K=\sqrt{2PY}$. The low part $2\le d\le K$ uses a single sampling bound with $Q=K$. Its weight energy is $\ll P^2L/(Y^2L)$, because there are $O(L)$ dyadic denominator blocks and $D^2/(PY)\ll1$ in each. Also $PY/N=P^2/T\le1$. The low part therefore costs $O(TL^{3/2})$ per $P$ block. Summing separately after Cauchy–Schwarz for every low $D$ would lose another $L^{1/2}$ here.

For $K<d\le KB_*$, use a single sampling bound with $Q=KB_*$. Every dyadic block meeting this range has $D>K/2$, so the constant term in the energy bound is absorbed by $D^2/(PY)$. The geometric sum of $D^2$ is $O(PY B_*^2)$. Thus the high weight energy is $\ll P^2B_*^2/(Y^2 L)$ and the cost per $P$ block is
\[
\ll TL B_*\sqrt{1+2(P^2/T)B_*^2}\ll TL B_*\left(1+\frac{P}{\sqrt T}B_*\right).
\]
This remains true if the high part is empty. The blockwise outer cap contains the exact condition $d\le\sqrt{pY}B$ since $p\le2P$; the exact condition stays in the grouped weights. There are $O(L)$ blocks in $P$, and their dyadic sum of $P/\sqrt T$ is $O(1)$. This gives the three error terms in the box.

For the offset $\mu(d)/\varphi(d)$, the absolute cost at fixed $P,d$ is $\ll T/\varphi(d)$: the taper cancels the outer logarithm, the two Chebyshev sums cost $PN=X$, $q\asymp Y$, and $\sum_{Y/(2d)<r\le Y/d}1/\varphi(r)\ll1$ by the totient moment above. This also covers short or empty windows. The same moment yields $\sum_{d\le Y}1/\varphi(d)\ll L$ by dyadic summation. The offset is thus $O(TL^2)$ even after summing in $P$, and is absorbed. No cancellation of offsets across divisors or Möbius log-saving is required.

## Scope and reproducibility

This bounds only the stated prime-pair coefficient and divisor band, not general arrays or the full centered residual. In this prime band $d=q$ is outside the negligibility cutoff; the part above the cutoff is not estimated here. Taking $B\asymp L$ gives only $O(TL^3)$ by this argument, not a lower bound or an obstruction to true cancellation. The [exact control](check.py) and [raw output](check.stdout) check finite structural identities and loss accounting, not the analytic maximal theorem or an asymptotic by experiment.
