# What a longer mollifier buys

Full level stops at exactly 7/8 for the Hermitian moments and real even local tests below. An explicit model still allows 1/8 doubles. This limits the information, not zeta. At 4/7 even the best one-sided variance bound misses 74.4%. At 17/33 our search reaches 71.4015%, not 71.51%.

## Simple proportion conditional on Disp(t) and the local inputs

| t | Mollifier | Fejer with standalone taper | Joint witness |
|---|---|---|---|
| 1/2 | 19/27 | 276640/392159 | 28775351646673536543464620047054136/40679666618181319676981896572475593 |
| 17/33 | 89063/125000 | 41134791547135/57683826095046 | 82803128607432978641839773572671936010904083629180220910613515671/115968268365380529387644081472968279022783786911410986046875642200 |
| 4/7 | 988/1331 | 988/1331 | 988/1331 |
| 2/3 | 98/125 | 98/125 | 98/125 |
| 1 | 7/8 | 7/8 | 7/8 |

Take A=E[F]=f(0)/2+∫f, 12V=f(0)²+∫f′² on [0,t]. For R=6t(1-u/t)(1+u), integration by parts gives V(R,h)=A_h whenever h(t)=0. Thus V(R,R)=(1+t)³-1. Cauchy-Schwarz gives 1-(1+t)⁻³, uniquely up to scale.

Extend f by zero. Write c_f(u)=(f(0)-f(u))/2+∫₀ᵘf-f(0)(u+u²)/2. For autocorrelations k of factors on [0,1], set μ=∫uk, W=∫uk²-μ², C=∫kc_f, s=2∫k-k(0)/2-μ. Use centered J with E[F conjugate(J)]=C, E|J|²=W. Assume k(0)+2μ-2Re J ≥ 2m∫k. On multiples F=0 and Re J≤-s.

For X=a(F-A)+bJ, b≥0, between-class variance gives simple proportion ≥ K/(1+K), K=(aA+bs)₊²/E|X|². Completing squares maximizes K at A²/V+(s-AC/V)₊²/(W-C²/V). At half with k=1-u, (A,V,C,gap)=(19/24,19/72,203/1920,31/1920). Joint witnesses solve the degree-six taper Gram system, searching factors 1+bz²+z⁴ (z=x-1/2) at the first two levels, not global optima.

## Unconditional character algebra

For odd prime k, summing nonprincipal characters at a/n gives (k-1)[a=n]-1. Thus the normalized nonprincipal Gauss sum is e(a/k)+1/(k-1), modulus ≤ k/(k-1). Substituting n=vm in each squared modulus gives k by orthogonality. Absolute summation costs (k-2)√k/(k-1). This adds t/2, not t, to exponent 1/2. Another √k would force t<1/2 for o(T).

The illustrative envelope max((1-φ)/2,(1+φ)/3) switches at 1/5 and stays ≤1/2. No dispersion estimate deriving it was supplied. Zero-extended sin⁴ on [1,2] cuts off direct samples jk/(dQ), not general Fourier samples. Prime k has no intermediate conductors.

Finite-image Artin holomorphy does not supply Kuznetsov cancellation across Maass and continuous spectra. RH would discharge RH alone in Bui-Heath-Brown (19/27) and reported Xu (71.27407%) and SDP (71.512%) results. No Lean import or paper was verified.

Run `taskset -c 14 timeout 35s /usr/bin/python3 -IB check.py` then `sha256sum -c SHA256SUMS`.

## The doors

By continuous spectral factorization, general L² factors cover even Bochner tests. For H=2-u-c_R, twice s-C_R is the quadratic form of H(|x-y|)-I. At the last three levels exact Legendre compression plus Hilbert-Schmidt remainder bounds the top eigenvalue below one. Thus s≤C_R; covariance Cauchy-Schwarz against F_R-A_R caps K at V(R,R).

At full level let v=(A_f,C_R) index centered variables (F_f-A_f,J_k). Assign means -v on doubles, v/7 on simples. Between-class covariance vvᵀ/7 removes precisely the R projection. `check_full_model` proves residual positivity. Add imaginary centered Gaussian noise on simples with 8/7 times residual covariance. Doubles obey the preceding bound; simples satisfy locality since |1-u+c_R/7|≤1 and |k|≤k(0). More information is necessary, not specifically shifted primes.
