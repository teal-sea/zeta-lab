# What the short prime data can actually force

Use the weight, X, L and h in the [fixed-cutoff calculation](README.md#1-fixed-question). The measured four averages near 0.16 are **not a proof**. Here is a control for any proposed proof: the usual second moments of linear prime sums, even with all the ordinary products in the short triangle, force only 1/400. A stronger proof has to use more than that data. This is not a ceiling for zeta, or for all known higher moment data.

## Sharp control for linear prime sums

Let H be the real space $L^2([0,1],u\,du)$ with constant vector e. For real bounded step functions f supported strictly below 1 write $Z_f=\sum_{p\le X}f(\log p/L)(\log p/L)p^{-\rho}$. Under RH the short pairing rule in Xu [1] gives the limiting data

$$E Z_f=-\langle f,e\rangle,\qquad E Z_f\overline{Z_g}=\langle f,g\rangle,\qquad E Z_f Z_g=0\quad (\sup\operatorname{supp}f+\sup\operatorname{supp}g<1).$$

The ordinary pairing in the last identity uses the product as a single short polynomial paired with 1. Its repeated-prime contribution tends to zero. We use only these data. Put $a=1-h=1/10$ and let $Y=Z_{1_{[0,h]}}$. For each $0<c<a$ the short sum $D=Z_{1_{[0,c]}}$ satisfies $E(\Im D)^2=E[(\Im D)(\Im Y)]=c^2/4$ in the limit. Expand $E(\Im Y-\Im D)^2\ge0$ at finite T and then let $c\uparrow a$. This proves $\liminf E[(\Im Y)^2]\ge a^2/4=1/400$.

**Matching construction for those data.** On $B=[a,h]$ reflect the squared coordinate by $v(u)=\sqrt{a^2+h^2-u^2}$. Let $Cf(u)=1_B(u) f(v(u))$ on B and zero elsewhere. This is a self-adjoint contraction: the map is an involution and $v\,dv=-u\,du$. Also $v^2-(1-u)^2=2(u-a)(h-u)\ge0$. Thus $\langle f,Cg\rangle=0$ on every required short rectangle. Take independent real Gaussian families indexed by H, the first with mean $-\langle f,e\rangle$ and covariance $(I+C)/2-e\otimes e$, the second centered with covariance $(I-C)/2$. Use them as the real and imaginary parts of $Z_f$. Both covariances are positive semidefinite: $I\pm C\succeq0$, $Ce=1_B$, and e has only a +1 component on B and a zero-eigenvalue component outside B. The squared inverse-weighted norm of e for $(I+C)/2$ on the complement of the nullspace is $\int_B u\,du+2\int_{B^c}u\,du=3/5<1$; apply Cauchy. Such families exist, for example by applying the operator square roots to the test vectors in two independent isonormal processes. The resulting raw Hermitian moment is the required inner product, and the raw ordinary moment is $\langle f,Cg\rangle$. In particular $E Y^2=2/5$ and $E[(\Im Y)^2]=(81/200-2/5)/2=1/400$. No zeta realization or compatibility with nonlinear observables is claimed.

## The fixed-cutoff implication

For the single taper $6(1-u^2)$, put $F=\zeta'(\rho)M(\rho)/L$ with the length-X Möbius polynomial as in the [endpoint calculation](../phase_input/README.md). **Assume separately** that the limiting mean is 7, the centered norm square is 7, and the real centered covariance with Y is $K=17739/20000$. This last value follows formally from integration of $3u-2u^3$ up to h using the continued mixed formula, not from Xu's proved range [1]. For $s=h^2/2=81/200$, $V_Y=s-s^2$, the equality case of the original 7/8 detector requires $E[(\Im Y)^2]\le V_Y-K^2/7=360057879/2800000000$ in the limit on that subsequence. Thus 7/50 is a convenient sufficient target, not a necessary threshold. At that target $\limsup\Re E Y^2\le1/8$. The weighted Cauchy argument of the endpoint calculation with $\mu=19/20$ and $D=V_Y+19(V_Y-7/50)$ yields a limiting weighted fraction at least $49\mu/(49\mu+7-K^2/D)=40209890000/45941817879>7/8$. If the hypotheses hold for every such weight, Xu's unweighting applies [1]. This statement uses neither the h-to-one limit nor the older 1/6 comparison. It is not a new unconditional fraction.

## Numerical provenance

`zeros_rs_scan_T30000.npz` is the project cache of critical-line ordinates, not a separately verified list of all zero labels with multiplicity. The floating-point diagnostic is for a single weight $W(x)=\exp(4-1/((x-1)(2-x)))$ on (1,2), zero elsewhere. This particular bump is smooth and flat at both endpoints but its closed support touches them, unlike a test compactly supported strictly inside that interval. It is a numerical diagnostic only. `scan.csv` contains the h=0.45 short control and h=0.9 sample. The two evaluations share input data, but accumulate complex exponentials and real sines separately. The higher-range norm square is still below the limiting 81/200. No trend extrapolation or multiplicity estimate is justified. Reproduce with `OPENBLAS_NUM_THREADS=1 python3 -IB replay_scan.py` (NumPy) and `python3 -IB calibration.py` (standard library). The latter checks rational constants and finite diagnostics; the continuum argument is above.

## Sources

[1] https://arxiv.org/abs/2611.34546v3
