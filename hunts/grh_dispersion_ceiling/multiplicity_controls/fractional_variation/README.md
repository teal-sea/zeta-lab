# Fractional variation of a bounded shifted ratio

Status: ordinary analytic derivation under RH, with finite floating-point checks planned below. Not independently reviewed or kernel checked. No new positive proportion is claimed. This folder uses D for the number of distinct sites, unlike the sibling two_widths note, which uses D for a sum of squares.

## Main inequality, saved before computation

Let T be large, L=log T, h=2*pi/L, I=(T,2T), N the number of zero labels in I, D the number of distinct sites in I, S the number of simple labels, and R=N-S the number of labels at repeated sites. Endpoints are excluded from N and D even when they are zeros. Put X(z)=xi(1/2+iz), F(t)=|X(t)/X(t+ih)|, g(t)=F(t)^p for any p>0, and V_p=TV_[T,2T](g)/2. Under RH:

    0 <= F <= 1,
    B_p = 1 - (F(T)^p+F(2T)^p)/2,       0<=B_p<=1,
    D >= V_p - B_p >= V_p - 1,
    S >= 2D-N >= 2V_p-N-2B_p,
    R/N <= min(1, 2(1-(V_p-B_p)/N))              (N>0).       (1)

Thus an actual analytic lower bound V_p >= (1-eta)N yields R/N <= 2eta+2B_p/N <= 2eta+2/N. Equation (1) is an inequality about exact repetitions, not a quadratic energy that also charges close pairs as repeats. We do not prove the required near-N lower bound.

## Infinite product, all labels, and one peak per distinct gap

RH gives the even genus-zero paired product

    X(z)=X(0) product_(gamma>0) (1-z^2/gamma^2),

with each positive ordinate repeated according to its multiplicity. There is no exponential prefactor: evenness removes the linear exponential, and the order-one Hadamard product paired at opposite roots gives the displayed product. The reciprocal-square sum converges by Riemann-von Mangoldt. On real t away from zeros it follows that

    log F(t) = -1/2 sum_(all signed zero labels gamma)
                            log(1+h^2/(t-gamma)^2).           (2)

Both positive and negative ordinates and all repetitions are included. The ratio tends to zero at a zero of any order and is positive elsewhere. Compact convergence away from zeros permits two derivatives. Writing x=t-gamma, each label contributes

    (log F)'  : h^2/[x(x^2+h^2)],
    (log F)'' : -h^2(3x^2+h^2)/[x^2(x^2+h^2)^2] < 0.       (3)

For successive distinct sites a<b, the first derivative tends to +infinity at a+ and -infinity at b-. A multiplicity m multiplies the corresponding singularity by m; all other terms have finite one-sided limits locally. Strict decrease therefore gives exactly one stationary point, the unique maximum M_(a,b) in (0,1). Raising to p changes neither the maximum location nor the monotonicity. The contribution of a complete distinct gap to half variation is exactly M_(a,b)^p, not p*M or M^(2p).

If D>=1 there are G=D-1 complete internal gaps, and

    V_p = sum_(internal gaps) M_gap^p + E_p,    0<=E_p<=2.  (4)

Each truncated edge contains no zero in its interior and has a strictly log-concave positive function, hence is unimodal. Its half variation equals its maximum minus half its external endpoint value, since its inner endpoint is zero. Consequently E_p<=2-(g(T)+g(2T))/2, proving V_p<=D+B_p. If D=0 the whole interval is unimodal, and its half variation is its maximum minus the average endpoint values when its maximum is internal, or half the endpoint difference otherwise. Both are at most B_p, so the same inequality holds. Endpoint zeros are treated by continuity; they remain excluded from D. Finally N>=S+2(D-S)=2D-S, proving (1). For fixed T, as p decreases to zero each complete-gap weight tends to 1. If neither endpoint is a zero and D>=1, E_p tends to 1 and V_p tends to D; if D=0, V_p tends to zero. These assertions are not uniform in T or in a gap collapsing to zero.

## A zeta-specific integral requiring no zero list

Set s0=1/2+it, s1=1/2+h+it. Functional equation and conjugation give |X(t+ih)|=|xi(s1)|. Define the explicit meromorphic expression

    Q(s)=1/s+1/(s-1)-(log pi)/2 + psi(s/2)/2 + zeta'(s)/zeta(s).

Then, with the values at zeros interpreted as an improper integrable expression,

    V_p = (p/2) integral_T^(2T)
             (|xi(s0)|/|xi(s1)|)^p
             |Re(i[Q(s0)-Q(s1)])| dt.                    (5)

RH ensures the right-hand denominator never vanishes. Near a zero of order m the integrand is O(|t-gamma|^(mp-1)), which is integrable for every p>0. Thus g is absolutely continuous on this finite interval. Formula (5) keeps the rational and gamma completion terms. It is not a prime-moment estimate. It needs evaluation of zeta and its logarithmic derivative, not an enumerated zero list. Quadrature on a fixed grid can miss extremely narrow zero dips; no grid convergence claim supplies a lower enclosure for (5).

## Quantitative comparison that permits tiny nonzero gaps

For an internal gap j=(a,b), write delta_j=b-a and d_j=delta_j/2 for its midpoint distance to the nearest zero site. Define the nonnegative midpoint potential

    A_j = (1/2) sum_(all labels gamma)
                     log(1+h^2/( (a+b)/2-gamma )^2).

The maximum is at least the midpoint value. Therefore

    V_p >= sum_j exp(-p A_j).                            (6)

For large T and h<=1 the standard unit-interval bound alone gives an absolute constant C, independent of gaps and p, such that

    A_j <= C L [h^2 + log(1+(h/d_j)^2)],
    V_p >= sum_j exp(-C p L [h^2+log(1+(2h/delta_j)^2)]).
                                                               (7)

Details of the standard input: Riemann-von Mangoldt in the form
N_+(u)=(u/(2*pi))log(u/(2*pi))-u/(2*pi)+O(log(2+u)) implies O(log(2+|u|)) signed labels in every unit interval. The labels at distance <1 from a midpoint in [T,2T] number O(L), and each logarithm is at most log(1+h^2/d_j^2). At distances k<=|x-gamma|<k+1, k>=1, the count is O(log(2+T+k)), including both signs. Use log(1+v)<=v and sum_k log(2+T+k)/k^2=O(L) to obtain the h^2 L tail. This proves (7) without minimum spacing or simplicity. Constants are not made numerical here, so (7) is an asymptotic comparison, whereas (1) and (5) have explicit coefficients.

For any cutoff 0<delta<=2h let K_delta be the number of complete distinct gaps of length <delta, not a count of ordered pairs. Then

    V_p >= (D-1-K_delta)
           exp(-C p L [h^2+log(1+(2h/delta)^2)]).         (8)

For example p=L^(-3) counts every gap delta_j>=h*exp(-L) with weight at least exp(-O(1/L))=1-O(1/L), even though such gaps are far below mean spacing. More generally nearly full credit holds when p L (1+log_+(h/delta_j))=o(1). A gap h*exp(-L^3) need not have nearly full guaranteed credit at p=L^(-3). Taking p even smaller moves this resolution, but no predetermined p(T)>0 resolves arbitrary unknown positive spacings uniformly from this argument.

Four separate effects must not be conflated:

* Exact repetitions reduce D compared with N. No positive gap is created by a repeated label.
* Crowding raises A_j because all nearby labels, including multiplicities, enter (2).
* Tiny but nonzero gaps have a positive peak for every fixed T, but may lose weight if p A_j is not small.
* The two external pieces cost at most two in (4), or one in D>=V_p-1.

## What the lower comparison does not prove

Equations (6)-(8) compare V_p to D, an unknown site count, not to N. Even if tiny-gap loss were o(N), they only give V_p>=D-o(N). Neither the O(L) local count nor (5) proves D=N-o(N). To obtain density one from (1), the precise still-missing input is

    V_(p(T)) >= N-o(N),                                  (9)

for some specified positive p(T), with the integral evaluated or bounded uniformly including all sharp dips. For a fixed positive fraction it suffices to prove V_p/N>1/2 by a fixed margin. We have established neither bound. It would be circular to infer (9) by first asserting D~N. A bound K_delta=o(N) on positive tiny gaps would remove that resolution loss but would not itself remove exact repetitions.

## An averaged alternative with no per-gap logarithmic factor

There is also a useful integrated bound from the same standard estimates. Let A(t)=-log F(t), with infinite values at the isolated zeros interpreted in the Lebesgue integral. Since

    integral_R (1/2)log(1+h^2/x^2) dx = pi*h,

we have

    J := integral_T^(2T) A(t) dt <= C h T L <= C' h N.     (10)

For clarity, the first identity follows by differentiation in h and the Poisson integral, then taking h down to zero. To prove the bound, the O(TL) labels in [T-1,2T+1] each cost at most pi*h on the whole line. Every label outside that padded interval is at distance at least one from every t in I. The unit-shell estimate used above gives a total pointwise outside potential O(h^2 L); integrate over length T and use h<=1. Riemann-von Mangoldt gives N asymptotic to TL/(2*pi). Tonelli applies because all terms are nonnegative. No zero spacing or multiplicity estimate stronger than the unit count was used.

For any cutoff delta>0, discard K_delta short complete gaps. On each remaining gap of length delta_j>=delta, the minimum potential satisfies min A <= (1/delta_j) integral_gap A. Also 1-exp(-p min A)<=p min A. Disjointness of gaps now proves the averaged comparison

    V_p >= D-1-K_delta - (p/delta) J
        >= D-1-K_delta - C' (p h/delta) N.               (11)

This really replaces a per-gap O(L) crowding penalty by an averaged bound. At delta=h*sqrt(p), the non-short-gap loss is O(sqrt(p)N). In contrast to (7), the loss in (11) is inverse-linear in the cutoff and therefore poor at exponentially tiny cutoffs. The two comparisons are complementary and both remain valid without simplicity. Formula (11) still compares against D, not N, and K_delta remains unbounded here. Dense finite clusters with O(L) labels packed in an arbitrarily short interval meet the local bound and can make individual midpoint potentials arbitrarily large. Thus (10) is not uniform control of midpoint samples, and cannot justify dropping the short-gap count or the exact-repeat deficit. This is a limit of the input used here, not a no-go result for zeta or for an averaged method.

## Literature and evidence limits

Read-only reference supplied in the task: Milinovich, arXiv:1106.1154, studies moments at extrema. No external fetch was performed in this local-only run, and no theorem from that paper is used. The observable here is the maximum of the bounded shifted ratio in each distinct gap, raised to a fractional power, not a moment of the unshifted function at its extrema. This distinction is mathematical scope, not a literature priority assertion.

Finite rational-root examples and their captured stdout are supplied alongside this note. They check the exponent, all-label multiplicities, edge allowance, midpoint lower comparison and a changed-parameter tiny-gap case. Floating-point peak locations and variation values are checks, not enclosures or statements about actual zeta zeros.
