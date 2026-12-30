# Inverse-fiber slopes: an arithmetic bound, and the remaining atom

Status: ordinary analytic argument, no external review or proof kernel. RH is assumed, not tested. No little-o estimate or new simplicity proportion is claimed.

## Quantitative outcome

Use the exact Xi, L, b=pi/L, Q, N, E and constants A,c,K_0 of ../peak_branch_bridge/README.md. There are regular radii

    exp(-L^3)/2 < r < exp(-L^3),
    exp(-L^3/2) < R < exp(-L^3/3),

for which, assuming RH and the standard Montgomery restricted pair-correlation theorem,

    E <= Delta(R,r)/log(R/r) <= R_Q(R) <= (1/6+o(1)) N.       (1)

In fact the upper estimate holds for every regular R in the indicated interval and every regular 0<r<R. This is a constant bound, not o(N). Its arithmetic input is an established RH theorem, not the pair-correlation conjecture. The constant 1/6 is optimal only within the Fejer dilation calculation below. Better classical pair tests exist. Neither that optimality nor our positive pair-measure example is an impossibility theorem for unrestricted arithmetic methods.

Two substantive points beyond the detector identity are supplied: the actual arithmetic evaluation giving (1), and an explicit positive measure with an extra exact-tie atom which agrees with *all* the restricted Fourier pair data. Thus retaining that arithmetic data but changing the fiber detector alone cannot establish little-o at the level of positive pair measures. Realizability of this measure as a zeta zero process is neither asserted nor needed for this limited information obstruction.

## 1. Cancel the harmonic trace exactly

Choose a further regular rho with R<rho<T^(-K_0). The predecessor's boundary estimate makes U_rho={z in Q:|B(z)|<rho} relatively compact. Its components are simply connected, and their proper maps to the target disk have total degree N. For a regular target w in this disk, define the norm

    F(w) = product_(z in U_rho, B(z)=w) B'(z),

with inverse roots counted by multiplicity. This is a single-valued holomorphic function. To check extension at a branch value v, write B(z)=v+a(z-c)^(k+1)+... . The product of B' over the k+1 local branches has a zero of order k at v. Therefore the divisor of F is exactly the critical divisor pushed into the target, with collisions summed, not counted once.

Put M(t)=(2pi)^(-1) integral_0^(2pi) log|F(t exp(i theta))| dtheta. Jensen subtraction gives

    M(R)-M(r)=Delta(R,r).                                  (2)

This also describes the averaged derivative slope integrated between the radii. Any zero-free factor exp(h(w)) of F contributes Re h(0) to both means and cancels *exactly*. No boundary estimate on log|B'| is substituted for this cancellation.

At the zero over a zeta site of order m, B(z)=a(z-z_0)^m+... . The local norm has order m-1. Thus

    F(w)=w^E G(w),
    M(R)-M(r)=E log(R/r)
      + sum_(0<|B(c)|<R) ord_c(B') log(R/max(r,|B(c)|)).     (3)

Every summand is nonnegative. This proves the lower estimate in (1). It is finite even at repeat zeros.

The shifted logarithmic derivative version makes the cancellation cost explicit. Let

    D(z)=B'(z)/B(z)
        =Xi'/Xi(z-ib)-Xi'/Xi(z+ib).

Its inverse-fiber norm is F(w)/w^N. At each distinct site D has a simple pole, whatever the multiplicity m of Xi there. Under inverse-fiber norm that site contributes pole order one, because the m roots of w=a(z-z_0)^m supply total exponent -1. Consequently its zero-target order is -s, and

    slope of log-norm B' = N - s + nonzero branch charges.

In zeta coordinates Xi(z)=xi(1/2+iz), this D is i times the difference of xi'/xi at s+b and s-b, s=1/2+iz. We keep all analytic gamma and elementary completing terms intact. Although their contributions to D are analytic, they are additive inside D, and cannot simply be dropped from log|D| as harmonic terms. What cancels in (2) is the zero-free multiplicative factor of the holomorphic norm F, not an arbitrary analytic addend of D. The residual E=N-s does not disappear. Equations (2)-(3) alone are not an arithmetic estimate. We next evaluate a genuine arithmetic majorant.

## 2. Confine the charges, then evaluate their arithmetic cost

Take

    delta_T=4 sqrt(2) b exp(-L^2/(36A)).

For L sufficiently large, specifically L^2>=840A and L^2/3>K_0 in addition to the predecessor's height conditions, its midpoint-potential proof with target exp(-L^3/3) gives a vertical separating barrier across every complete gap of length at least delta_T. This is the same proof as its equations (9)-(10), with the coefficient 1/3 retained in the exponent. It uses only RH, the canonical product and the unit-count input.

Make blocks of consecutive sites linked by positive gaps shorter than delta_T. Write q_j for their multiplicity-weighted label counts. No component of U_R crosses a block separator. The proper-map identity therefore gives

    R_Q(R) <= sum_j (q_j-1).                               (4)

This includes exact ties automatically. Each block has diameter at most N delta_T. Since N=O(TL), this diameter is o(1/L). This deliberately loose diameter bound avoids any false inference from the number of short edges to the number of clusters.

For fixed 0<lambda<1 set

    f_lambda(u)=(sin(pi lambda u)/(pi lambda u))^2,
    hat f_lambda(alpha)=lambda^(-1)(1-|alpha|/lambda)_+,
    W(v)=4/(4+v^2).

The standard dyadic RH consequence of Montgomery's theorem is

    sum_(gamma,gamma' in Q's ordinate interval)
      f_lambda((gamma-gamma')L/(2pi)) W(gamma-gamma')
       = (lambda^(-1)+lambda/3+o(1)) N.                    (5)

Both sums use labels, including separate labels at a repeated site. The normalization is important: the zero-frequency delta contributes 1/lambda, while the evaluated prime term contributes

    integral_(-lambda)^lambda |alpha| lambda^(-1)
                         (1-|alpha|/lambda) dalpha=lambda/3.

Thus (5) uses the arithmetic formula F_T(alpha)=T^(-2|alpha|)L+|alpha|+o(1) on compact subintervals of |alpha|<1, with its usual integrated error. It is not a conjectured formula for larger alpha. One may first use smooth approximations to the triangle strictly within this interval.

For clarity concerning dyadic and endpoint conventions: subtract the cumulative formulas at 2T and T, using the common L scale. The cross-seam contribution is o(N). Indeed unit bins on either side of the seam have O(L) labels; the kernel is bounded by min(1,C/(L^2 d^2)) at physical separation d. Pairs in the bounded seam neighborhood cost O(L^2); the remaining bin pairs cost O(sum_(d<=4T) d/d^2)=O(L), before the harmless W factor. Changing endpoints by at most one similarly costs O(L^2). Logarithmic rescaling in the two cumulative formulas tends to one, with support still strictly below one. This proves (5) for the actual alpha,beta chosen in the predecessor, not only for an unrelated cumulative zero list.

On pairs of labels in the same block the summand in (5) is 1-O((LN delta_T)^2). After subtracting the N self pairs, positivity and (4) yield

    (1-o(1)) sum_j q_j(q_j-1)
        <= (1/lambda+lambda/3-1+o(1)) N,
    2 R_Q(R) <= sum_j q_j(q_j-1).                          (6)

The local loss is explicitly O((LN delta_T)^2), hence at most O(T^2 L^2 exp(-L^2/(18A))). It tends to zero. First let T grow at fixed lambda, then let lambda increase to one. This proves (1), since Delta<=R_Q(R) log(R/r). The function

    C(lambda)=(1/lambda+lambda/3-1)/2

is strictly decreasing on (0,1] and has infimum 1/6. A double-label block attains the inequality q(q-1)>=2(q-1). These two facts precisely state the sharpness claimed for this particular bound. They do not say actual zeta attains it.

## 3. A rigorous information obstruction after the arithmetic evaluation

Here the class being obstructed is explicit: positive pair-measure arguments using only Montgomery's Fourier data on |alpha|<1. This is not a barrier for all inverse-fiber integrals or all consequences of RH.

Use Fourier convention hat f(alpha)=integral f(u) exp(-2pi i alpha u) du. Put g_a(u)=(sin(pi a u)/(pi a u))^2, with its continuous value at zero, and set

    h(u)=4g_2(u)-g_1(u)-4 cos(6pi u) g_(1/4)(u),
    epsilon=1/100000,
    nu_epsilon=(1+epsilon) delta_0
                 + [1-g_1(u)-epsilon h(u)] du.             (7)

This is an even positive locally finite measure. Here are quantitative positivity checks, not just a formal signed perturbation.

For |u|<=1/100, g_a(u)>=1-pi^2 a^2 u^2/3 and cos(6pi u)>=1-18pi^2u^2. The two latter factors are nonnegative on this interval, so their product is at least 1-(18+1/48)pi^2u^2. Since g_2<=1,

    h(u)<=-1+(869/12) pi^2 u^2 < 0.

For 1/100<=|u|<=1/2, the triangular Fourier representation and 1-cos x>=2x^2/pi^2 for |x|<=pi give

    1-g_1(u)>=4u^2/3>=1/7500.

For |u|>=1/2, g_1(u)<=4/pi^2<1/2, giving the same lower bound. Finally |h|<=9, and 9 epsilon<1/7500. Thus the density in (7) is nonnegative everywhere, including the central interval where h is negative.

Since hat g_a(alpha)=a^(-1)(1-|alpha|/a)_+,

    4 hat g_2(alpha)-hat g_1(alpha)=1  for |alpha|<=1.

The modulated last term has Fourier support in [11/4,13/4] and its negative reflection, so it vanishes on that band. Therefore hat h=1 there, and for EVERY smooth test with Fourier support strictly inside (-1,1),

    integral f dnu_epsilon
      = f(0)+integral f(u)[1-g_1(u)] du.                   (8)

The right side is exactly the RH restricted-pair arithmetic functional. The measure nevertheless has an extra positive atom epsilon at zero, beyond the unit self atom. This is an exact-tie atom, not a narrow bump, and it survives every allowed band test simultaneously. At the label-accounting level a population of doubles would pay two off-self ordered ties per unit excess, so this atom has excess price epsilon/2.

This proves that positivity plus the entire restricted Fourier pair functional, not merely its one Fejer value, cannot force the extra atom to vanish in the positive-pair-measure relaxation. The example is not claimed to be a realizable point process, to satisfy higher correlations, or to be the zeta zero measure. Those are important possible escape routes. The constant epsilon is a convenient rigorous witness, not the optimal compatible atom. Equation (3) is a separate sharp local obstruction: arbitrary harmonic subtraction cannot erase the actual E log(R/r) term, as the squared-Xi numerical control illustrates.

## 4. What is still missing, and relation to neighboring work

For the asked little-o conclusion one needs an arithmetic estimate genuinely stronger than (5), or arithmetic control of F(w) over actual inverse fibers which is not reduced to that restricted pair functional. In exact terms the remaining nonnegative quantity is

    E + [sum_(0<|B(c)|<R) ord_c(B')
                    log(R/max(r,|B(c)|))]/log(R/r).

RH unit counts give E<=N and the confinement scale, not its vanishing. A pointwise multiplicity bound such as O(L/log L) does not bound the density of double sites. Standard prime evaluation yields (6) with a positive constant, not an unquantified error that can be declared little-o. We have not proved that RH alone cannot imply the target, nor that all arithmetic methods have a positive ceiling.


## 5. Execution and evidence

`check_fibers.py` evaluates actual completed-zeta values at the first positive zero, takes b=1/4, and solves inverse fibers numerically at target radii 1e-9 and 1e-6. Eight angular nodes are used. The base Xi ratio has measured slope 0. Its squared and cubed controls have measured slopes 1 and 2, respectively. These controls are powers of the actual evaluated function, not additional actual zeta multiplicities. They reject the false assertion that harmonic cancellation also removes the tie atom. A second adverse control rejects using lambda=3/2 outside the proved arithmetic support. Exact rational checks cover 100 cluster orders, five Fejer costs, 201 Fourier-band values, and the rational positivity margins in (7).

Raw stdout and the run receipt are in `checks.json` and `RUNS.md`. This is finite floating quadrature with no interval enclosure, no assurance of high-height behavior, and no numerical RH verification. The written proofs of (1) and (7)-(8) are not independently reviewed. Run with the pre-existing system python3 and mpmath 1.3.0,  Resource limits used: one affinity-pinned core, 550 MiB address space, 90 second timeout.

## Sources and pinned inputs

* H. L. Montgomery, The pair correlation of zeros of the zeta function, Proc. Sympos. Pure Math. 24 (1973), 181-193. Restricted Fourier theorem and Fejer simplicity argument. Public scan: https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/montgomerypcc.pdf . The Fourier support restriction is retained here.
* S. A. C. Baluyot, D. A. Goldston, A. I. Suriajaya, C. L. Turnage-Butterbaugh, Pair Correlation of Zeros of the Riemann Zeta Function I: Proportions of Simple Zeros and Critical Zeros, https://arxiv.org/html/2501.14545v3 . Contemporary account of Montgomery's Fejer kernel and the stronger Montgomery-Taylor optimization. We do not claim the Fejer constant is the best known one.
* Predecessors: ../peak_branch_bridge/README.md and ../ramification/README.md Their localized boundary separation and proper-map arguments are inputs, not reverified RH assertions.

The cancellation here is a holomorphic norm trace over B=w; its evaluated arithmetic input is Montgomery's theorem. No transfer to a different completed derivative operator or horizontal logarithmic displacement is claimed.
