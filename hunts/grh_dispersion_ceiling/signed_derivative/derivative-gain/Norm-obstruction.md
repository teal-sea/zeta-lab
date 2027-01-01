# What fails if the signs are discarded

This note uses the notation of [the reduction](Reduction.md). It combines the full real-kernel energy calculation, the prime-pair lower bound and the long-factor cut. The lower bound concerns the **right side of one specific inequality**, not the sum being bounded. Logarithms in equivalents can use either $\log T$ or $L=\log(T/(2\pi))$.

## 1. Energy of the full real projection

For squarefree $q>1$, let $n_+(q)$ be the number of even primitive characters. Pairing each character with its conjugate shows that $\Re K_q$ is the sum with even primitive characters alone. The additive Fourier expansion of $K_q$ in the reduction with $a=1$ has only reduced frequencies $h/q$. Taking real parts pairs $h$ with $-h$ and does not change this denominator. By character orthogonality and the primitive Gauss norm,

$$q^{-1}\sum_{m\bmod q}|\Re K_q(m)|^2=\varphi(q)n_+(q).$$

Even squarefree $q$ have no primitive characters. For odd squarefree $q>1$,

$$n_+(q)=\frac12\left(\prod_{p\mid q}(p-2)+\mu(q)\right).$$

Indeed, the primitive count is the product by the Chinese remainder theorem. Its signed parity count is $\sum_{d\mid q,\ d\mid 2}\varphi(d)\mu(q/d)=\mu(q)$. At a prime the mean square is $(p-1)(p-3)/2$; at six it is zero.

Write $u_{q,h}$ for the additive Fourier coefficients of $b(q)\Re K_q/(q\varphi(q))$. Parseval gives $\sum_h|u_{q,h}|^2=b(q)^2n_+(q)/(q^2\varphi(q))$. The diagonal in $\sum_m H(m)^2$ is

$$D=\sum_q \left(\frac{qT}{2\pi}+O(1)\right) \frac{b(q)^2 n_+(q)}{q^2\varphi(q)}.$$

Every off-diagonal term sums a nonconstant exponential on the exact intersection $I_q\cap I_{q'}$, an interval. Different reduced frequencies are separated on the circle by at least $Y^{-2}$. The absolute row sum of the reciprocal distances to one frequency is $O(Y^2\log Y)$ by ordering the neighbors on each side. The geometric sum and $2|uv|\le |u|^2+|v|^2$ bound the full error by $O(Y^2\log Y\sum |u|^2)=O((Y\log Y/T)D)$. This uses every denominator once and does not assume the dyadic windows agree.

For $g(q)=\mu^2(q)1_{2\nmid q}\prod_{p\mid q}(p-2)/(p-1)$, the parity correction to $D$ is $O(T\log\log Y/(YL^2))$. The Dirichlet series of $g$ divided by $\zeta(s)$ has factors $1-2^{-s}$ and, for $p>2$,

$$1-\frac{p^{-s}}{p-1}-\frac{p-2}{p-1}p^{-2s}.$$

Absolute convergence to the right of $1/2$ and elementary convolution give mean $C=\tfrac12\prod_{p>2}(1-2/p^2)$ with summatory error $O_\epsilon(Y^{1/2+\epsilon})$. On the upper dyad the square of the polynomial in $b$ is $64\log^2(Y/q)/(9L^2)$ times $1+O(1/L)$. Summation by parts gives $C(\log 2)^3/3$ for the limiting weighted sum $\sum g(q)\log^2(Y/q)/q$. Hence

$$\boxed{\|H\|_2^2\sim C_H T/L^2,\qquad C_H=\frac{8(\log 2)^3}{27\pi}\prod_{p>2}(1-2/p^2)>0.}$$

This calculation requires neither RH nor a conjecture on the coefficients $A$.

## 2. The energy persists after a smaller-divisor cut

Define $H_{\le D_0}$ by keeping only $d\le D_0$ in the first projection formula, including the nonunit indicator. For any $D_0\le \sqrt Y$, the bound $|b(q)|\ll1/L$ on the dyad gives uniformly

$$|H_{\le D_0}(m)|\ll L^{-1}\sum_{d\le D_0}\frac1d\sum_{Y/(2d)<r\le Y/d}\frac1{r\varphi(r)}\ll \frac{D_0}{YL}.$$

The inner estimate follows from $r/\varphi(r)=\sum_{e\mid r}\mu(e)^2/\varphi(e)$ and $\sum_e1/(e\varphi(e))<\infty$. The support has length $O(X)$, so for $D_0=o(\sqrt Y)$ the smaller part has norm $o(\sqrt T/L)$. The complementary kernel $H_{>D_0}$ has the **same leading squared norm** as the full one. This avoids assigning a full reduced denominator to a truncated character projection, which would be incorrect. This observation alone does not bound its signed pairing with $A_V$ at the desired scale.

## 3. Prime pairs supply a floor even after the coefficient cut

Let $J=(X/(4\pi),X/\pi]$ and $a=8/5$. For distinct primes $p<s$, $a_1(ps)=2\log p\log s$, while $a_2(ps)=0$ because $\Lambda$ and each of the two logarithms require a nonunit. For $p^2$, $a_1(p^2)=(\log p)^2$ and $a_2(p^2)=0$; squares cost $O(\sqrt X L^5)$. In the uncut sum choose the smaller prime through $\sqrt{X/(4\pi)}$. The remaining boundary interval up to $\sqrt{X/\pi}$ costs $O(X L^4)$ since both primes are of order $\sqrt X$. For the cut $A_V$, only $p\le T^{13/20}$ survives and the coefficient has just one copy of the logarithmic product. In both computations the other prime ranges over endpoints proportional to $X/p\gg\sqrt X$.

Apply the prime number theorem to that inner sum, uniformly in $p$. For the outer sum use $\sum_{p\le z}\log p/p=\log z+O(1)$ and partial summation, which also handles arbitrarily small primes. With $F(u)=au^2/2-u^3/3$, the resulting equivalents over the integers in $J$ having exactly two prime factors counted with multiplicity are

$$\sum |A(m)|^2\sim \frac{3}{\pi}F(a/2) XL^5=\frac{128}{125\pi}XL^5,$$

$$\sum |A_V(m)|^2\sim \frac{3}{4\pi}F(13/20) XL^5=\frac{1183}{6400\pi}XL^5.$$

These are subfamily energies, not an asymptotic for the entire coefficient norm. There is also reinforcement, not cancellation, in the uncut coefficient on a product of three distinct primes: $a_1>0$ and $a_2=-6\log p_1\log p_2\log p_3<0$.

## 4. Decision

For the remaining pairing, even after both cuts, the direct global Cauchy bound obeys

$$\frac{\|A_V\|_{\ell^2(J)}\|H_{>D_0}\|_2}{TL^3}\ \ge\ \left(\sqrt{\frac{1183 C_H}{6400\pi}}+o(1)\right)\frac{T^{3/10}}{L^{3/2}}\longrightarrow\infty.$$

Thus optimizing these two norms separately cannot reach the target. For a solution, the negative part of the normalized correlation of the two remaining vectors must in particular be $o(T^{-3/10} L^{3/2})$. That is necessary, not generally sufficient. A localized decomposition retaining arithmetic alignment is not ruled out. Neither a large norm nor a sign in a finite example disproves the desired one-sided estimate.