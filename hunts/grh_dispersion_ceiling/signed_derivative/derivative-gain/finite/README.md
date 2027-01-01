# Finite signed derivative-moment diagnostic

The six measured top-conductor sums alternate in sign. Their absolute size in units of `T L^3` fell from `0.00178066436` at `T=128` to `0.0000148394386` at `T=4096`. This is a finite observation, not an asymptotic estimate. The two moments did not cancel before summing over `m`: at each measured height the joint absolute summand control agreed with the separately absolutized moments to the displayed precision. There was substantial cancellation after summing, including a large cancellation between the top and proper divisor pieces of the primitive conductor kernel.

| T | Projected cM2 | Projected LM1 | Signed S = cM2 − LM1 | S / (T L³) | Signed score contribution |
|---:|---:|---:|---:|---:|---:|
| 128 | 0.967386359 | 7.20887237 | −6.24148602 | −0.00178066436 | −0.0196668354 |
| 256 | 4.05085425 | −10.1491725 | 14.2000268 | 0.00108861891 | 0.0120234275 |
| 512 | −3.70340199 | 1.26208241 | −4.9654844 | −0.000113815422 | −0.00125705283 |
| 1024 | −1.97651677 | −15.209326 | 13.2328092 | 0.0000977865061 | 0.00108001888 |
| 2048 | −2.62485474 | 9.53961644 | −12.1644712 | −0.0000306521498 | −0.000338542624 |
| 4096 | −39.4321401 | −55.9700316 | 16.5378916 | 0.0000148394386 | 0.000163896579 |

At `T=4096`, the absolute per-conductor and absolute summand controls were `183.019117` and `494788.619`, respectively. The signed magnitude retained `9.03616%` and `0.00334242%` of those controls, and `17.3349%` of `abs(cM2)+abs(LM1)`. The `d=q` and `d<q` pieces were `−14148.6741` and `+14165.2120`. Even conductors account for `−4412.4096` of the top piece and the exact opposite contribution in the proper piece; the large offset is not confined to even conductors. The 25 squarefree semiprimes contributed `+45.3017957`; the other 20 squarefree conductors contributed `−28.7639042`. There were 14 positive, 15 negative and 16 exactly zero full conductor sums. The normalized negative part of the total was zero at `T=256,1024,4096`; the nonzero normalized negative parts at `T=128,512,2048` were `0.00178066436`, `0.000113815422`, `0.0000306521498`.

In the same largest-height window, changing `−L a1` to `+L a1` gave `−95.4021717`, dropping the proper divisors gave `−14148.6741`, dropping the unit indicator gave `−5541.35628`, and using the other Gauss convention gave `+71.5013722`. These changed inputs are controls, not proposed replacements. The complete ladder, splits, cancellation ratios, absolute controls and resource figures are in [audit.stdout](audit.stdout). Raw JSON Lines for each height retain the exact stored floats for the group and per-conductor sums, including the moment cross product before summation.

## What was computed

Set `c=225/256`, `L=log(T/(2*pi))`, `y=T^(3/5)` and `u=log(k)/log(T)`. The taper is `b(k)=mu(k)*(1-u/0.6)*(1+u)` for `k<=y`, and zero otherwise. The arrays encode `a1=Lambda*log` and `a2=−Lambda*log*log*b`, with Dirichlet convolution and `log(1)=0`. Their signs follow from `zeta'/zeta=−sum Lambda(n)n^(−s)` and `zeta'=−sum log(n)n^(−s)`. The implementation iterates exact prime powers for `Lambda`, counts the two orders of distinct factors in `log*log`, and keeps all terms from `b`, including `b(1)=1`. Integral conductor endpoints are set by integer fifth powers; the window endpoints use a rational enclosure of `pi` verified by a Machin-formula bracket.

For squarefree `q` with `y/2<q<=y`, let `w(q)=b(q)/(q*phi(q))`, and let `K_q(m)` be the real primitive kernel proved below. For `qT/(2*pi)<m<=qT/pi`, set `X_qm=w(q)K_q(m)c*a2(m)` and `Y_qm=w(q)K_q(m)L*a1(m)`. We sum `S=sum(X_qm−Y_qm)`, without dropping either the kernel signs or the convolution signs. `Abs q` is `sum_q abs(sum_m (X_qm−Y_qm))`; `Abs (q,m)` is `sum_(q,m) abs(X_qm−Y_qm)`. The triangle controls take the two moments separately in the same expressions, before subtracting them. Each cancellation ratio reports the fraction retained, so smaller means more cancellation; an undefined zero-denominator ratio is recorded as `null`. The run also accumulates `sum X²`, `sum Y²`, `sum X*Y` and `sum (X−Y)²`, and checks that the `−2*sum X*Y` cross term is present. Semiprimes are conductors with exactly two distinct prime factors. All nonsquarefree conductors have zero outer weight and are omitted.

The score contribution follows algebraically from the `−M1` and `−2 Re M2` terms in the supplied decision note. The signed price used here is `2c*S/((T L/(2*pi))*L^2) = 4*pi*c*S/(T L^3)`, with `T L/(2*pi)` the requested proxy, not a counted zero total. The diagnostic only evaluates the supplied top-conductor finite expression. It does not assert that a contour formula valid at shorter lengths extends to `theta=0.60`, does not account for the other conductors or the analytic errors, and does not prove a bound for the full moment, the gain or the fraction of simple zeros. The magnitudes and signs are binary64 numerical results, not rigorous interval enclosures. No model values enter the calculation.

## Conductor projection and Gauss convention

Write `e_q(a)=exp(2*pi*i*a/q)` and `tau_q(psi)=sum_(a mod q) psi(a)e_q(a)`. Under the frozen convention we sum `tau_q(conj(psi))*psi(−1)*psi(m)` over primitive characters. If `m` is a nonunit, it is zero by the character extension. For units `a,m`, expand `tau_q(conj(psi))` and apply primitive inclusion-exclusion: summing `conj(psi(a))*psi(−m)` over primitive characters equals `sum_(d|q) mu(q/d)*phi(d)*1_(a=−m mod d)`. This follows because every character modulo `q` is induced from one primitive conductor and ordinary character orthogonality at `d` is `phi(d)*1_(a=−m mod d)`.

For a fixed `d`, set `r=q/d`. The Chinese remainder factor of `e_q(a)` on `d` is `e_d(−m*inverse(r mod d))`. The factor on `r`, summed over its units, is the Ramanujan sum at `inverse(d mod r)`, which is `mu(r)` because squarefree CRT factors each nontrivial prime-unit sum as `−1`. Thus the real primitive kernel on units is exactly `sum_(d|q) mu(r)^2*phi(d)*cos(2*pi*m*inverse(r mod d)/d)`, with `d=1` contributing `1`. The `d=q` term is the full-character `e_q(−m)` projection before taking the real part. For even squarefree `q`, the CRT factor at `2` in the full primitive kernel is `1+e_2(odd)=0`; equivalently, every term for an even divisor cancels its partner at half that divisor. The production arrays store this structural zero exactly while retaining both pieces.

The decision note writes `tau(psi)` without explicit conjugation. With the additive phase as fixed above, taking that literally imposes `a=−inverse(m) mod d` instead of `a=−m mod d`, because orthogonality now applies to `psi(−ma)`. Thus this alternative evaluates the original kernel at the inverse unit residue. The two real kernels need not agree, even though negating just a real cosine's argument would not distinguish them. For `q=35, m=17`, direct Gauss enumeration gave `−23.0024406821` versus `+28.4466436840`. The frozen conjugated convention is the primary one.

## Replay and evidence

Run from this directory. The launcher refuses to overwrite a run label. For a fresh replay with the capture verifier, place the four scripts in a fresh directory first and use these labels there.

```bash
bash run.sh check check.py
for t in 128 256 512 1024 2048 4096; do
    bash run.sh "t$t" diagnostic.py "$t" || exit "$?"
done
bash run.sh audit verify_capture.py
```

[check.py](check.py) independently enumerates the unit-group characters by cyclic subgroup extensions, removes characters factoring through any proper divisor, explicitly sums roots of unity for both Gauss conventions, and enumerates ordered convolution products by trial division. It checked 135 residue cases, including 63 nonunits, 726 coefficient values, and eight complete conductor windows at `T=20,32,64`. The largest observed absolute errors were `2.732e−13` in the kernel, `2.842e−14` in the coefficients, and `3.731e−14` in the per-conductor window comparisons. Match tolerances were `2e−10` absolute for the kernels and `2e−10 + 2e−12*max(abs(a),abs(b))` for coefficient and small-window comparisons. All four mutations were detected. See [check.stdout](check.stdout) for raw values and [PROTOCOL.md](PROTOCOL.md) for the frozen test design.
