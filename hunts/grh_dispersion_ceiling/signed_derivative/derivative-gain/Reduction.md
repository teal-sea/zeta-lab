# What can be removed from the signed top-conductor sum

Working analytic derivation on a specified finite sum. It does not extend Bui and Heath-Brown's moment theorem or give a new proportion of simple zeros. The reductions below do not need RH. The connection to simple zeros does.

## Normalization and sign

Use $T\to\infty$, $Y=T^{3/5}$, $X=YT$, $L=\log(T/(2\pi))$, $c=225/256$, and $e(x)=\exp(2\pi i x)$. Write $b(n)=\mu(n)(1-u/(3/5))(1+u)$ for $n\le Y$, $u=\log(n)/\log T$, zero otherwise. For ordinary Dirichlet convolution, let

$$a_1=\Lambda*\log,\quad a_2=-\Lambda*\log*\log*b,\quad A=c a_2-L a_1.$$

At squarefree $Y/2<q\le Y$ set $I_q=(qT/(2\pi),qT/\pi]$ and

$$K_q(m)=\sum_{\psi\bmod q}^*\tau(\bar\psi)\psi(-1)\psi(m),\quad H(m)=\sum_q \frac{b(q)1_{I_q}(m)}{q\varphi(q)}\Re K_q(m),\quad S=\sum_m A(m)H(m).$$

The star selects primitive characters, $\tau(\chi)=\sum_{v\bmod q}\chi(v)e(v/q)$. This explicitly fixes the ambiguous bar in the planning note: we project the additive phase $e(-m/q)$ of [Bui and Heath-Brown, (3)](https://arxiv.org/pdf/1302.5018v1). With this definition of $\tau$, omitting the bar would project an inverse residue instead. It is not a harmless conjugation of the real sum. The target concerns $\max(0,-S)$, not a sum of the negative parts. The signed contribution would be $2c S/(NL^2)$ in the score if the longer moment decomposition is justified, with $N\sim TL/(2\pi)$.

## Two exact versions of the primitive projection

For units $m$, inclusion and exclusion over the conductor gives

$$K_q(m)=\sum_{d r=q}\varphi(d)e(-m\bar r/d).$$

Here $\bar r$ is the inverse modulo $d$, and the $d=1$ phase is one. Nonunits give zero **before** the divisor sum. Indeed the primitive orthogonality weight at a unit $v$ is $\sum_{d\mid q,\ v\equiv-m\bmod d}\mu(q/d)\varphi(d)$. Summing $e(v/q)$ over those lifts gives $e(-m\bar r/d)\mu(r)$ by the Chinese remainder theorem. The two Möbius factors multiply to one. For a prime $p$ the answer on units is $1+(p-1)e(-m/p)$. For $q=6$ the four terms cancel on both units and there is no primitive character. On $m=0$ the divisor expression alone would give six.

A second version exploits the vanishing of the additive transform of a primitive character at a nonunit. For $(a,q)=1$, every $v$ satisfies

$$K_q(av)=\sum_{f\mid q}\varphi(f)\mu(q/f)\sum_{h\bmod q,\ (h,q)=1,\ h\equiv-a\bmod f} e(hv/q).$$

Indeed $\tau(\bar\psi)\psi(v)=\sum_h\bar\psi(h)e(hv/q)$ and the same orthogonality applies. If $(a,q)>1$, the left side vanishes. No zero frequency occurs. The two versions serve different purposes: the latter cannot be used for a single term of the former as if it still had full conductor.

## Remove long logarithmic factors, keeping both sharp endpoints

The algebraic factorization is

$$A=(\Lambda*g)*\log,\qquad g=-L\delta_1-c(\log*b).$$

For $a\le U\ll X$ and weights $w(a)\ll_\epsilon T^\epsilon$, sum $w(a)\log v\,K_q(av)$ over $av\in I_q$, allowing a further interval restriction in $v$. The entire sum with the outer weights of $S$ is

$$\ll_\epsilon T^\epsilon (U+Y).$$

To see this, partial summation costs $O(\log T/\|h/q\|)$ at each unit frequency, where the norm denotes distance to the nearest integer. In the progression $h\equiv-a\pmod f$ with $r=q/f$, the reciprocal distances sum to $O(r(\log(2q)+1/\|a/f\|))$ for $f>1$, using the closest point and the two harmonic tails. For $f=1$ omit the reciprocal term since zero is excluded. Multiplication by $\varphi(f)$ costs at most $q/r$. Over $a\le U$ coprime to $q$, the reciprocal term sums to $O((U+f)\log(2f))$ by grouping full and partial residue blocks. Sum over divisors and absorb divisor and logarithmic factors into $T^\epsilon$. The result before the outer weight is $O_\epsilon(q(U+q)T^\epsilon)$. Summation with $|b(q)|/(q\varphi(q))$ on the dyad proves the claim. This proof uses neither a frozen interval nor a uniform bound on individual discrepancies.

Take $V=T^{13/20}$ and replace each standalone $\log$ in $A$ by $\ell_V(n)=1_{n\le V}\log n$, not truncating $\Lambda$. Write the result as $A_V$. In $a_2$, split the discarded representations disjointly: first logarithmic variable $>V$, then first $\le V$ and second $>V$. In each part the complementary product is $\le X/(\pi V)\ll T^{19/20}$; its divisor-bounded weights meet the hypothesis. The same applies to $a_1$. Thus

$$S=\sum_m A_V(m)H(m)+O(T^{39/40}).$$

This removes representations, not entire integers. The restricted coefficient depends on $T,m$ only. That independence is necessary to apply a second reduction without charging any of the removed terms twice. In particular $|A_V(m)|\ll (\log T)^3\tau_3(m)$ on the common shell $X/(4\pi)<m\le X/\pi$: first sum the $\Lambda$ factor by $\sum_{d\mid n}\Lambda(d)=\log n$ and bound the remaining factorization count.

## An obstruction that survives this cut

For primes $T^{3/10}<p\le T^{1/2}$ and prime $s$ with $X/(4\pi)<ps\le X/\pi$, one has $p<V<s$ for all large $T$. Then $a_2$ is zero because three nonunit factors are required. Exactly one term of $a_1$ survives, so $A_V(ps)=-L\log p\log s$. The pairs do not double count. The prime number theorem on the inner interval gives uniformly

$$\sum_s (\log s)^2=(1+o(1))\frac{3X}{4\pi p}\log(X/p).$$

A second partial summation over $p$ gives the contribution of this subfamily alone to $\sum_m |A_V(m)|^2$:

$$\left(\frac{3}{4\pi}\int_{3/10}^{1/2} t(8/5-t)\,dt+o(1)\right) X(\log T)^5=\left(\frac{143}{2000\pi}+o(1)\right)X(\log T)^5.$$

Thus the signed combination cannot produce a power saving in the global coefficient norm, even after the long-factor step. This is not a lower bound for $|S|$. It leaves open cancellation when the coefficient and the kernel are kept together.
