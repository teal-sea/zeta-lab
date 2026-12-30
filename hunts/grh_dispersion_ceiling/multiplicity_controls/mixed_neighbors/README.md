# Pricing the same exterior labels with two different kernels

## Conditional result

Under exactly the granted RH, Xu fixed-parameter moments and rational dual, and Young-based sampled-detector transfer in `../ordered_contacts` and `../mean_scale_transfer`, the ordered-contact ceiling, and consequently the actual two-width prime-energy excess, improve to

    J0 <= R_mix = 0.28812864180025993... .
    limsup_T (Theta_U-N)/N <= R_mix.

The decimal is an approximation; the exact rational is in `stdout.json`. In particular R_mix < 0.288128641801. This is an ordinary conditional analytic derivation with exact rational and directed-interval checks, not a proof-kernel certificate or an upstream audit. It is not a record claim. All recorded widths, counts, coefficients and transfers are reused without recalculating the supplied Xu constants.

The saving over the old SAME t=9/5 scalar optimization using the supplied unrounded Xu decimal is at least 2.8684198202e-11, with the printed value rounded for display and the positive exact difference checked. This comparison uses the supplied prefix 0.71274066841887961... as the interval [0.71274066841887961,0.71274066841887962]. It does not confuse that number with 0.7127406684. The new bound deliberately uses the weaker rounded U, so it remains valid without treating an unprinted digit as known. No new evaluation of the unrounded dual was made.

## 1. Common population and the unspent exterior credit

Use the exact dyadic label list, own counts k_i(a), and B_i=1(k_i>=1) of ordered_contacts. All expectations below are label-normalized, not normalized by B. Put x_k=E 1(k_i=k) and J=sum k x_k. The statements mean common height-first subsequential limits, or their finite-height inequalities followed by the stated limits. They do not add independently selected limsups.

Let f_H be the Fourier transform on [-1/2,1/2] of the even Legendre profile with coefficients

    (1,-4639/25000,6847/100000,-2811/100000,
       1861/100000,-67/5000,13/1250),

and f_star the transform of the recorded Section 4 profile with coefficients

    (1,-95913/10^6,16977/10^6,-1307/10^6,244/10^6).

These are coefficients of P_(2m)(2u), not monomial coefficients. Write K_H=f_H^2 and K_star=f_star^2 on real normalized lag x=gap log T/(2pi). Both have value one at zero. At an interior arithmetic exponent use its actual dilated kernels instead, taking the endpoint only after the height limit.

For each row i in B let E_H(i), E_star(i) be the sums of the corresponding nonnegative kernels over labels other than self and ALL of its k_i close contacts. No label already paid as a close contact is in either exterior sum. Retaining those terms in the two granted transfers gives

    E B [h(k)+lambda E_H/2] <= U,
    E B [c_t(k)+t E_star] <= V(t),                         (1)

in the limiting sense. Here h(k)=1+lambda(k-1)/2,
 c_t(k)=[1+t(k-1)/2]^2, and t=9/5. For the second inequality the positive bracket is A_k+t E_star/2, A_k=1+t(k-1)/2>=1. Its square is at least A_k^2+t A_k E_star >=c_t(k)+t E_star. The extra exterior square and (A_k-1)t E_star are discarded, not sold again. The same L2 triangle argument with BF_t as ordered_contacts controls the full bracket. The O(a^2 k) close-contact error is relative to A_k, independently of exterior size. Thus no fourth moment, maximum occupancy or uniform additive error inside a square is assumed. The first inequality retains the lower-sign multiplier lambda/2, not lambda.

Multiply (1) by the recorded positive alpha,beta:

    alpha=161000000000/172605176711,
    beta=11605176711/172605176711,
    W(x)=alpha lambda K_H(x)/2 + beta t K_star(x).

The same exterior labels are now priced with BOTH kernels. They are not two disjoint populations. Counting a directed row (i,j) in each of two different valid budgets is permissible because each budget is paid once, with its own multiplier. Its combined cost is W, not two separately minimized kernels. The all-integer identity is

    alpha h(k)+beta c_t(k)-k
        = gamma (k-1)(k-2),   gamma=beta t^2/4>0.          (2)

The exterior terms for k>=2 can be discarded. For k=1, precisely self and its sole partner have been paid already.

## 2. Packing and the mixed-kernel floor

Fix A=8 mean spacings. Among k=1 rows call a row isolated if it has no other label outside self and partner within A mean spacings. Every such isolated row belongs to a two-label component: any additional close neighbor of its partner would be within A of the row once a is small. Distinct such components have representatives separated by at least A-O(a) mean spacings. Their count is at most (N+o(N))/(A-O(a)); each component has at most two isolated labels. This also follows by greedy consumption of disjoint windows of length A-O(a). Riemann-von Mangoldt gives the normalized span N+o(N); endpoint windows cost O(1), not an uncontrolled deletion of pair mass. Hence the isolated-label fraction is at most 2/A in the height-first, then a-to-zero limit.

Every remaining k=1 row has at least one exterior label at lag |x|<=A. We certify

    min_(0<=x<=8) W(x) >= m = 1/500000000.                 (3)

Therefore, writing d=2/A=1/4 and R=alpha U+beta V,

    J + gamma sum_(k>=3)(k-1)(k-2)x_k
          + m (x_1-d)_+ <= R.                            (4)

This is the general density-sensitive statement. It retains the full own-count distribution, is valid when B is small, and never divides by B or assumes a positive transverse displacement. Under RH all ordinates are already on the critical line; zero transverse slope causes no loss of (4). For any other fixed A with a verified mixed floor m_A, replace d,m by 2/A,m_A. The floor is for the SUM of the different kernels. Neither individual kernel has a positive minimum on this interval.

### Interval certificate, not a blind grid

`check_mixed.py` reuses only the sibling neighbor_slack directed integer interval primitives and rigorous Machin pi/trigonometric enclosures. It does not execute its main or recompute any moment constant. It evaluates spherical-Bessel recurrences for both profiles and their first derivatives, with every operation rounded outwards at scale 10^65. On [0,1/2], each profile is pointwise greater than 1/2 and the cosine transform of 1 is at least 2/pi, so both transforms exceed 1/4. On [1/2,8], at midpoint z of an interval of radius r,

    f([z-r,z+r]) subset f(z)+f'(z)[-r,r]+[-3r^2,3r^2],

since |f''| <= pi^2 sum |C_m|/3 < 6. A leaf is accepted only when the weighted SUM of the squared absolute interval lower bounds is at least m. Otherwise it is bisected. This localizes work around possible small values or roots and automatically prices the other transform there. The complete contiguous cover has 185 visited nodes and 93 accepted leaves. Root-possible H boxes, the rigorous lower bound for star on each, and the minimum leaf payment are printed. Loose enclosures may produce root-possible boxes without actual roots; this cannot create a false lower bound. No root enumeration or sampled signs are being used as continuum coverage.

Fix psi<1 and every detector and smooth cover before height tends to infinity. The actual kernels converge uniformly to the displayed kernels on [0,A] as psi tends to one, so for every epsilon>0 their mixed floor is at least m-epsilon sufficiently near the endpoint. Use (1)-(4) at those fixed admissible parameters, with their actual convergent budgets and multipliers, then take the endpoint limit and epsilon to zero. A strictly positive margin above m is recorded by the interval leaves, but no estimate uniform in a height-dependent psi is needed. The sharp dyad transfer is the same positive smooth-cover transfer as ordered_contacts, retaining all labels and nonnegative costs.

## 3. Exact adjusted integer dual, including the tail

A square-only consequence, valid for every k>=2, is

    c_t(k)-c_2 k/2
        =(k-2)[t^2 k/4-(1-t/2)^2/2] >=0.

Thus with q=1-2/c_2>0 and r=2V/c_2,

    J <= r+q x_1.                                        (5)

Combine (4), discarding its nonnegative tail, with (5). For x_1<=d use (5); for x_1>=d intersect the increasing line r+q x_1 and decreasing line R-m(x_1-d). The intersection and exact resulting bound are

    x_cross=(R+m d-r)/(q+m),
    R_mix=(q R+m r+m q d)/(q+m).                          (6)

The checker verifies d<x_cross<1 and r+q d<R_mix<R. This is a solved dual, not a truncation at k=2: with u=q/(q+m), v=m/(q+m), the new multipliers are

    alpha'=u alpha,  beta'=u beta+v 2/c_2.

At k=1, alpha'+beta'+u m=1, and at k=2,
 alpha' h(2)+beta' c_2=2. For every integer k>=3 the slack is the nonnegative combination of (2) and the displayed square-only factorization. The right side is alpha' U+beta' V+u m d, exactly (6). A nonnegative population supported at k=1,2 attains the aggregate-plus-square relaxation, as checked exactly. This is sharp for that relaxation at fixed m, not asserted sharp for both original exterior budgets, all configurations, all refits or additional witnesses.

For additional density information, put b=E B. The original budgets also imply, for b>0 and t>0,

    J <= [sqrt(b V(t))-(1-t/2)b]/(t/2),
    (lambda/2) J+(1-lambda/2)b <= U,

by Cauchy on the SAME B population. At b=0 define J=0 using the bounded own-count second moment and uniform integrability, not division by b. At t=0 the unsolved form is simply b<=V(0); the linear budget and (4) still make sense, and no division by t is allowed. A mixed floor requiring both positive prices is not claimed when one price vanishes. These formulas distinguish genuinely small bad-label density from the specific decimal extremizer.

## 4. Energy transfer, execution and limitations

Use exactly Theta_U, the width schedule w=2pi/(log T)^2, and the overlap kernel from ordered_contacts Section 5. Its proved implication is

    limsup_T (Theta_U-N)/N <= J0 <= R_mix,
    limsup_T Theta_U/N <= 1+R_mix.

There is no equality between this excess and J0. The fixed schedule can miss slower mean-scale collapse. The new charge does not force any little-o statement, does not remove a positive mass of doubles, and does not prove density-one simplicity. For example the scalar density b=J=x_1=1/4 has zero payment in (4) at A=8 and remains below both budgets. That is a limitation of this explicit bound, not a realization of all arithmetic moments. Ordered further neighbors or a third witness might sharpen it, but are not needed for the strictly positive unrounded comparison and are not claimed here.

Replay from the repository root:

    python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/mixed_neighbors/check_mixed.py

`stdout.json` is actual raw output. `execution.json` records one core, a 630 MiB address-space cap, exit zero and measured resources. `resources.txt` preserves the first failed launcher: the optional external timing utility was absent, exit 127 before any mathematics ran; a stdlib resource wrapper replaced it. Three deliberate wrong-factor or shared-zero controls are rejected. The all-integer coverage is analytic factorization, not checking finitely many integers. The granted source inputs are not independently verified.

Final replay correction: the added t=0 fixture first failed because integer true division produced a float. Replacing zero by Fraction(0) restored exact arithmetic. The corrected final checker passed with identical mathematical stdout; an additional changed-floor run was rejected. The saved output uses the corrected exact-arithmetic version.
