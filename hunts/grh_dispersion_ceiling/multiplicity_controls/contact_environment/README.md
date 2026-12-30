# An arithmetic neighborhood charge, including symmetric doubles

## Result and boundary

Conditional on RH and the granted fixed-parameter explicit-formula / Xu inputs, every adversarial positive-density label mask has a quantitatively positive number of neighbors outside a chosen self-plus-partner dyad, at a fixed density-dependent radius. No transverse-fluctuation hypothesis is needed. In particular this charges perfectly symmetric doubles with B=0.

At label density p=1/4 one fixed witness forces more than 0.0063 directed outside-dyad incidences per ALL labels within normalized radius A<2.7. At p=0.2731472 the same witness forces more than 0.015. Its actual radius is approximately 2.6902095463. Compare the crude packing radius 2/p, respectively 8 and approximately 7.3220593. These are incidence bounds, not fractions of distinct centers with a neighbor: the degree is not capped.

This does NOT establish pair-to-single prevalence. The outside label can be in another double or larger cluster. The precise missing statistic is identified below. It does establish the requested tested alternative: a positive population-level spatial payment for every two-kernel cost strictly positive on the stated compact lag interval, on the actual arithmetic labels, not independent samples. It does not eliminate doubles or improve a published simplicity constant by itself.

## 1. Frame and a signed compact-frequency minorant

Use ell=log(T/(2pi)), I=(T,2T], N the label count including multiplicity, d_ij=(gamma_j-gamma_i)ell/(2pi). Every target sum retains ALL zero labels, including those outside I. E denotes N^{-1} sum over centers in I. Let m_i in {0,1} be any mask, p_T=E m. For each selected center delete its self label and one specified partner at |d|<=eta. Partners may depend arbitrarily on the configuration. The theorem applies, in particular, to k_i=1 labels; it does not require the mask to be recognizable by an arithmetic detector.

Fix 0<h<1/6 and t>0, independently of T. Define

    S_h(x) = [sin(pi h x)/(pi h x)]^6,
    f(x) = 4 pi^2 x^2 (1-4 pi^2 t x^2) S_h(x),
    A = 1/(2 pi sqrt(t)),   M = 1/(4t).

Then f is real and even, f(0)=0, f<=0 outside [-A,A], and f<=M inside: use S_h<=1 and max_{0<=y<=A^2} 4pi^2 y(1-y/A^2)=pi^2 A^2=M. All denominators are positive. At infinity f=O_{h,t}((1+|x|)^{-2}), so the full label sum is absolutely convergent. Near zero |f(x)|<=C_{h,t} x^2. The origin is a removable singularity, not an omitted label.

With Fourier convention exp(-2pi i u x), let g be the sixfold convolution of the uniform density on [-h/2,h/2]. Then

    g(u) = 1/(120 h^6) sum_{k=0}^6 (-1)^k binom(6,k)(u+3h-kh)_+^5,
    w(u) = fhat(u) = -g''(u)-t g''''(u).

The derivative identity follows from Fourier(x^2 S)=-g''/(4pi^2) and Fourier(x^4 S)=g''''/(16pi^4). In particular w is continuous, piecewise cubic and Lipschitz, with support [-3h,3h] strictly inside (-1/2,1/2). No endpoint-frequency theorem is being used.

## 2. Arithmetic mean and variance on the same labels

Put D_i=sum_j f(d_ij), j_w=integral_0^{3h} u w(u)du, q_w=integral_0^{3h} u w(u)^2 du. The restricted pair formula and signed explicit formula give

    E D = mu+o(1),             mu=w(0)+2 j_w,
    D_i = w(0)-2 Re J_w(rho_i)+r_i,   E|r|^2=o(1).

Xu v3 Lemma 4.3 gives E J_w=-j_w+o(1) and E|J_w|^2=q_w+o(1), by signed polarization. For the ordinary moment E J_w^2=o(1), use the prime-supported polynomial: its square has length T^{6h}<T; distinct-prime products have zero von Mangoldt main term, repeated primes contribute o(1), and the prime-power remainder has L2 norm o(1). The ordinary moment cannot be replaced by the Hermitian moment. Consequently

    Var D = V+o(1),           V=2 q_w-4 j_w^2.              (1)

The negative mean-square term is essential. The explicit-formula remainder is in L2, so the passage to variance follows by Cauchy, not by pointwise small error on a rare mask. The bounded piecewise-polynomial coefficient w fits the signed fixed-weight extension of the granted data. The sixfold spline has sufficient continuity for the usual explicit formula; smoothing w and taking a fixed-data limit also gives this statement. The gamma-factor main term is w(0) log(gamma/(2pi))/ell=w(0)+O(1/ell), uniformly on the fixed dyad. Pole terms vanish for fixed 3h<1/2. Keep ell frozen at the dyad scale, rather than differentiating a height-dependent real-space dilation.

Source as DATA only: `xu-2611.34546v3.txt`, Lemma 2.5 lines 434-473 and Lemma 4.3 lines 715-733; the same signed ordinary/Hermitian calculation is already stated in ../transverse_contacts/README.md Section 3. These inputs are granted here, not independently reverified.

The sharp-dyad arithmetic moments follow by partial summation of the fixed-polynomial initial-segment identities (Xu text line 473). For real-space approximation and tail removal, restrict targets first to [T/2,3T]. On this range a fixed positive interior Fejer cover and cell-square Cauchy give O(N) pairs per unit lag bin uniformly in the translate; sum the unit-bin suprema of the O(1/x^2) envelope. For all remaining signed ordinates, the distance from a center in (T,2T] is at least T/2. Sum dyadically over distance shells [D,2D]: Riemann-von Mangoldt gives O(D log(2D)) targets in each shell, and the envelope contributes O((D ell)^-2) per target. The sum is O(log T/(T ell^2))=o(1) per center. Together these bounds justify retaining all outside-dyad targets. It is not legitimate to discard an endpoint collar merely because it has o(N) labels when degrees are unbounded. Here no such collar is discarded, and the original signed D and its variance keep every target.

## 3. Population inequality and actual spatial payment

Cauchy on the SAME arithmetic label probability space, with the centered indicator, gives exactly

    E(m D) >= p_T E D - sqrt(p_T(1-p_T) Var D).

Write C_T(A) for N^{-1} times the number of ordered pairs (i,j) with m_i=1, j neither self nor its chosen partner, and |d_ij|<=A. Since the contribution of the deleted partner is O(eta^2) per selected center, and every remaining outside-interval contribution is nonpositive,

    M C_T(A) >= p_T mu - sqrt(p_T(1-p_T)V)
                         -O(p_T eta^2)-o_T(1).            (2)

This also proves a lower bound for the signed outside-dyad f interaction itself. For any subsequence p_T->p, first T->infinity at fixed data, then eta->0, obtain

    liminf C_T(A) >= Q(p;h,t)
       := 4t [p mu-sqrt(p(1-p)V)].                        (3)

For exact doubles eta=0 throughout. For a fixed physical partner scale 2pi R/log^2 T, eta=R ell/log^2 T->0. For the height-first k=1 contact mask, first fix its small contact radius and then shrink it after height. A compactness subsequence handles varying p_T; no mask-independent rate or height-varying detector is claimed.

If W>=0 everywhere and w_A=min_{|x|<=A} W(x)>0, for example a fixed sum of two nonnegative kernel squares with no common zero on this interval, its outside-dyad spatial cost obeys

    liminf E sum_{j outside dyad} m_i W(d_ij) >= w_A Q(p;h,t),

whenever Q>0. This is a joint spatial inequality on actual labels. No independent sampling, conditional Xu formula, or assumption about B is involved. If W is one particular source kernel with zeros, min W can be zero; a two-kernel statement is not automatically a payment in that one kernel's dual. Any arithmetic upper budget must price the same W before claiming a numerical improvement.

## 4. Exact witness and all positive densities

For h=4/25, t=7/2000 the Fourier support is [-12/25,12/25], and the exact integrals give

    mu = 317055/8192,
    V  = 26629374775/58720256.

Positivity is decided with mu>0 and p mu^2>(1-p)V, with no numerical square root. At p=1/4 the exact margin is 64562116575/1879048192; at p=170717/625000 it is 298876929679/3758096384. The checker certifies Q>63/10000 and Q>15/1000 respectively by squaring positive rational gaps. Display-only values are approximately 0.00636379669 and 0.01516040530. A<27/10 follows already from pi>3.14. A short rational t-grid selects the same witness for both densities; there is no claim of global optimality over signed bumps.

There is a construction for EVERY fixed p>0, not just these two examples. Set t=h^2/20. Exact spline integration yields

    mu = (7/10)/h^3 - 1/h,
    V  = (591/1400)/h^4 - 1/h^2.

Choose any fixed rational 0<h<=1/10 with h^2<=p/4. Then mu>= (69/100)/h^3, V<= (591/1400)/h^4, and

    p mu^2-(1-p)V
       >= h^{-6} [p(69/100)^2-(591/1400)h^2] > 0.

The final strict inequality follows from (69/100)^2>591/5600. Thus Q>0 at A=sqrt(20)/(2pi h). Choosing h comparable to min(1/10,sqrt(p)/2) gives A=O(p^{-1/2}) for small p, rather than 2/p. Constants and size may depend on fixed p BEFORE taking height. There is no uniform conclusion along p=p(T)->0.

## 5. Precisely what is still unpriced

Let S_j indicate an actual singleton under the contact convention being used. The required pair-to-single incidence is

    C_PS = E sum_j m_i S_j 1_{j outside dyad, |d_ij|<=A}.

Equation (3) bounds C_PS+C_PB, not C_PS. To infer a positive C_PS, a sufficient missing input is an upper bound C_PB<Q. The existing small-radius own-neighbor budgets constrain contacts near zero, not the degree of other bad labels at radius 2.7. The unmarked arithmetic variance used here does not provide that upper bound. Restricted global higher costs could in principle price C_PB, but no adequate such estimate is established in these notes. Merely having a positive singleton density is insufficient.

The checker includes a geometric segregated configuration with 100 double sites at spacing 2 and 600 singleton sites beyond a separating gap. Its bad-label fraction is 1/4; other double sites lie within 2.7 but no singleton does. It is NOT claimed to fit the arithmetic moments. It isolates the false deterministic inference from nonpartner to singleton. Macroscopically separated blocks can have asymptotic mean density one with a negligible separating-gap cost; geometry alone does not repair it.

Even an additional positive cost at every p>0 would not by itself prove vanishing p from an arithmetic upper bound with positive residual U. One would need the total cost to exceed that residual, or a further equality-face argument. We have proved a conditional neighborhood/spatial-charge theorem, not eliminated a positive-density double population, solved simplicity, or produced a new conjecture as a conclusion.

## 6. Execution and evidence grade

Run from the repository root:

    python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/contact_environment/check_environment.py

The stdlib checker exactly integrates cubic Fourier pieces and their squares with Fraction, checks continuity/support endpoints and scaling, rational positivity margins and readable incidence floors. Its changed control t=1/100 has negative mu and is correctly rejected despite a positive squared margin. A deliberately false independent-mask lower bound is rejected by an adverse scalar law. The segregated-label control rejects the identification of every nonpartner with a singleton.

stdout.json and execution.json are real execution receipts. Development had one failed run: a variance nonnegativity assertion was incorrectly applied to the algebraic scaling reference h=1, which is outside the arithmetic bandwidth. It was removed from the algebraic reference and retained inside the admissible certificate interface. The admissible formulas and outputs were not altered to hide a failure. Final replay is compared byte-for-byte, with one CPU and 600 MiB address-space cap. This is exact finite arithmetic plus an ordinary conditional analytic derivation, not independent analytic review, proof-kernel verification, upstream verification or high-height zeta computation.

The original development had one failed assertion: variance nonnegativity was incorrectly applied to the algebraic h=1 reference, outside the arithmetic bandwidth. The guard was retained only in the admissible interface. Final exact finite checks passed; this correction is not independent analytic review. Original execution counts remain in execution.json, distinct from PUBLIC_REPLAY.json.
