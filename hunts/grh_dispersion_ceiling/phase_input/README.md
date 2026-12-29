# What one extra phase measurement would buy

**Conditional calculation, not a new proportion for zeta.** The first two detector moments alone give 7/8. A sufficiently strong phase bound for a longer prime sum would improve that conditional calculation. This note takes the cutoff toward one, unlike the [separate fixed-cutoff test](../fixed_phase/README.md). The exact test below needs only an upper bound on one real number, not an asymptotic formula for every longer product. Two inputs remain open: the long-mollifier continuation at theta=1 and this upper bound. These are derivations for this study, not conclusions asserted in the cited papers. In the mollifier sum $\mu(n)$ denotes the Möbius function; the scalar parameter $\mu$ below is unrelated.

| Upper bound on the new number | Exact implication under the endpoint moment assumptions | Weight mu | Taper parameter b |
|---|---:|---:|---:|
| 1/4 | 10089/11519 = 87.5857...% | 9/10 | 120/143 |
| 1/5 | 256/291 = 87.9725...% | 4/5 | 15/7 |
| 1/6 | 579/655 = 88.3969...% | 3/4 | 60/19 |

## Measurement and order of limits

Use Xu's weighted expectation over zeros counted with multiplicity [1]. Let $S$ indicate a simple zero, $p=E S$, $L=\log(T/2\pi)$ and

$$Y_h(\rho)=\sum_{\log q/L\le h,\ q\ \mathrm{prime}}(\log q/L)q^{-\rho}.$$

Take the height limit first for fixed $h<1$, then $h\uparrow1$. The extra input is

$$\limsup_{h\uparrow1}\limsup_{T\to\infty}\Re E(Y_h^2)\le\tau.$$

This is not $E|Y_h|^2$. The ordinary square subtracts the imaginary energy from the real energy, instead of adding it. For fixed $h<1/2$ the ordinary square has mean tending to zero by the product and pairing rules in [1]. For $h>1/2$ the prime pairs with $\log(qr)/L>1$ escape this argument. More precisely, the contribution with $\log(qr)/L\le1-\epsilon$ vanishes for every fixed positive epsilon. The unresolved part includes the boundary. Do not set the full answer to zero.

## Detector data

Write $F=\zeta'(\rho)M_f(\rho)/L$, with $M_f(s)=\sum_{\log n/L\le1}\mu(n)f(\log n/L)n^{-s}$ and $f(1)=0$. This detector vanishes at every repeated zero. Use RH and **assume** the appropriate continuation of the weighted detector and mixed formulas of [1], section 8.2, at theta=1. Equivalently, for the inequality assume only the moments below. We do not assert that GRH proves the continuation. Xu's mixed theorem uses theta below 1/2 [1].

In the iterated limit, with centered covariance taken in real part,

$$E F=A=f(0)/2+\int_0^1 f,\quad E|F-A|^2=V=(f(0)^2+\int_0^1(f')^2)/12,$$
$$E Y=-1/2,\quad E|Y|^2=1/2,\quad K=\Re E[(F-A)\overline{(Y+1/2)}]= f(0)/12+\int_0^1 (1/2-u)f(u)\,du.$$

The first two Y moments use the short pairing rule, with each factor of length exponent below one. For K integrate Xu's D1 against the constant kernel up to h, then let h increase to one. The terms in $\int f$ cancel before centering, and $\int_0^1\int_u^1 f(v)\,dv\,du=\int_0^1 v f(v)\,dv$. The uncentered mixed moment is $-f(0)/6-\int_0^1 v f(v)\,dv$ [1].

## Proof of the conditional implication

Put $I=E(\Im F)^2$ and $R=\operatorname{Var}(\Re Y)$. Then $R\le\tau/2$, and the imaginary variance of Y is $1/4-R$. Since $F=SF$, Cauchy applied to the real part gives $I\le V-(1/p-1)A^2$. For $0<\mu<1$ apply weighted Cauchy to the real and imaginary parts of the centered covariance:

$$K^2\le [(1-\mu)(V-I)+I]\,[R/(1-\mu)+1/4-R]\le [V-\mu(1/p-1)A^2]D,$$
$$D=1/4+\mu\tau/[2(1-\mu)].$$

These inequalities can first be applied to finite expectations with exact centering, replacing A by the real mean and I by the imaginary variance. The discarded squared imaginary mean is nonnegative. Take a subsequence realizing the liminf of p, then the stated limits for the moments. No interchange or convergence of the new moment is needed. This is a weighted bound, not an automatic unsmoothing claim.

Use $f=f_0+b f_1$, $f_0=6(1-u^2)$ and $f_1=1-3u^2+2u^3$. Direct integration gives $A=7+b$, $V=7+2b+11b^2/60$, $K=1+11b/60$. With $b=1/(D-11/60)$ we have $V-K^2/D=A>0$, so

$$p\ge\frac{\mu A^2}{\mu A^2+V-K^2/D}=\frac{\mu A}{1+\mu A}.$$

The table is exact substitution. More generally the result beats 7/8 iff $\mu b>7(1-\mu)$ for this choice. Equivalently $\mu(1-7\tau/2)>7(1-\mu)/15$. Thus **any fixed nonnegative upper bound below 2/7 suffices** by taking mu sufficiently close to one.

Why that cutoff? At equality $p=7/8$, Cauchy forces $F_0=8S$ in mean square. Thus $1=K_0^2\le 7R$, requiring $\tau\ge2/7$. Equality in the old model would force too much of the prime sum to lie along the real axis.

## Feasibility controls, not models of zeta

The reduced data for $F_0,F_1,Y$ have a joint law at the threshold. Take $P(S=1)=7/8$, $F_0=8S$, $F_1=F_0/7+iU$, $Y=-1/2+(F_0-7)/7+i(U+W)$. Let U be a symmetric random sign times S times a constant giving variance $17/420$, and W independent centered real of variance $1/15$. This gives the prescribed moments, $\Re E Y^2=2/7$, and the required support. Alternatively for each table cap let $S=1$, choose independent centered real and imaginary parts of $Y+1/2$ with variances $\tau/2,1/4-\tau/2$, and set $F_j=A_j+4K_j(Y+1/2)+U_j$. Independent of Y, use a centered real noise vector U of covariance $V_{ij}-4K_iK_j$, positive definite by the checked minors. These controls demonstrate nonvacuity and separation for this reduced set of moments only. They are not realizations of the whole one-letter relaxation, the entire analytic continuation, or actual zero data.

## Independent benchmark and alternatives

**Unitary matrices.** Let $U$ be Haar unitary of size N, choose one eigenangle $\phi$ uniformly from that matrix, and replace $Y_h$ by $-N^{-1}\sum_{j=1}^{\lfloor hN\rfloor}e^{-ij\phi}\mathrm{Tr}(U^j)$. Averaging its ordinary square over the marked eigenangle adds a third trace at frequency $-j-k$. The individual trace means vanish by rotation, so this moment equals the third cumulant. Soshnikov's formula (2.12) gives $(j+k-N)_+$ for $1\le j,k\le N$ [4]. For $d=(2\lfloor hN\rfloor-N)_+$ the result is $d(d+1)(d+2)/(6N^3)$, tending to $(2h-1)_+^3/6$, then **1/6**. It also reproduces zero on the short side. This motivates a target, not a transfer theorem. Even the weaker cap 1/4 would work.

**Isolation.** Lamzouri proves unconditionally that for some fixed positive gap threshold at least 13/20 of zero labels are isolated, hence simple [2]. The percentage cannot be added to 7/8. For the normalized detector $G=F_0/8$, $E|S-G|^2=p-7/8$ under the endpoint assumptions. A positive lower bound for $E[1_{\rm isolated}|1-G|^2]$ in the same weighting suffices. The isolated count alone does not give it.

**Arithmetic localization.** For sufficiently large truncation, Sun's area count identifies a simple zero when a relatively compact negative component has count one. A component of count two may contain a close pair. At a fixed line zero of order m, the log width divided by cutoff tends to $-\pi/m$ [3]. This is not a uniform density estimate. A count of singleton components fully inside the height window is a separate geometric way to select labels for the same detector-error test.

## Replay

From the hunt root, run `sha256sum -c PHASE_SHA256SUMS` and then `python3 -IB phase_input/check.py`. See [the full replay](../RUNS.md). The checker verifies rational substitutions, the two reduced-law controls and finite unitary sums, not the analytic hypotheses. See `sources.json` for source excerpts.

## Sources

[1] https://arxiv.org/abs/2611.34546v3

[2] https://arxiv.org/abs/2610.26841v2

[3] https://arxiv.org/html/2611.39845v2

[4] https://arxiv.org/abs/2207.00674: Gaussian Fluctuation for Smoothed Local Correlations in CUE
