# Fixed-radius branching, height first

Status: ordinary analytic derivation under RH and the established restricted Montgomery pair theorem. Not independently reviewed or kernel checked. The finite controls below are not a proof of RH, a high-height computation, or interval enclosures.

## Result

Use exactly Xi, L=log T, b=pi/L, alpha, beta, Q and N from ../peak_branch_bridge/README.md. Count critical points with their orders, not distinct critical values:

    R_Q(r) = sum_{c in Q, |B(c)|<r} ord_c B',
    B(z) = Xi(z-ib)/Xi(z+ib).

Let G_T(a) count adjacent gaps, INCLUDING ties, shorter than a/L between the ordered multiplicity labels in (alpha,beta). Define

    C0 = lim_{a downarrow 0} limsup_{T -> infinity} G_T(a)/N.

Then

    lim_{r downarrow 0} limsup_{T -> infinity} R_Q(r)/N <= C0.       (1)

There is no factor two in this transfer. No regularity restriction on r and no finiteness hypothesis on the global inverse sheets are imposed. Components of {|B|<r} may cross the sides or top of Q. Only small, independently enclosed source rectangles are used for proper maps.

Here is a quantitative version with deliberately loose absolute constants. For K>=1, 0<epsilon<=1/(100K), and

    0 < r < r0(K,epsilon) := exp(-64 K log(64/epsilon)),

one has, as T tends to infinity at FIXED K, epsilon and r,

    R_Q(r) <= G_T(pi epsilon) + 51456 N/K + o(N).                 (2)

The height threshold may depend on the standard unit-count constant A, K and epsilon. The o(N) includes endpoint collars. In particular it is not asserted that a fixed K makes the bad-potential contribution o(N).

Writing s=log(1/r), one can take, for sufficiently large s,

    K=s/[256 log(s+64)],   epsilon=1/(100K).

These satisfy the displayed restrictions and r<r0. Thus the remaining bad-potential cost in (2) is O(N log(s)/s), in the height-first sense. Both the gap cutoff and the error tend to zero as r tends to zero. This removes the shrinking-with-height target restriction.

Established RH arithmetic gives the explicit baseline

    C0 <= cot(1/sqrt(2))/(2 sqrt(2)) - 1/4
       = 0.163749648160294... .                               (3)

The simpler Fejer calculation gives 1/6. Section 6 derives (3) directly from a permitted band-limited test. Neither estimate is little-o. Under the additional source inputs in `../mean_scale_transfer/README.md`, its height-first bound on C_T(a) proves the SAME quantity C0 <= 0.1436296658, so (1) gives

    lim_{r downarrow 0} limsup_{T -> infinity} R_Q(r)/N
        <= 0.1436296658.                                     (3a)

Indeed, for any finite ordered label list its number of adjacent gaps shorter than a/L is exactly sum_blocks(m-1). Replacing (T,2T] by (alpha,beta) changes this gap count and the normalizer by O_A(L), independently of block sizes: insertion or deletion of one endpoint label changes the adjacent-gap count by at most one. These errors are o(N). No identification of global inverse sheets or pointwise mean-scale confinement is needed. A result only for a superpolynomially shrinking cutoff would NOT suffice for (3a).

## 1. Potential moment, including the remote signed zeros

Scale the ordinate variable by b, so the zero labels are t_gamma=gamma/b and the shifted zeros of B are t_gamma+i. Tile the real axis by cells I_j of length 1 and centers x_j. For cells meeting the scaled ordinate interval of Q define

    P_j = sum_all_signed_labels 1/[1+(t_gamma-x_j)^2].

The sum includes multiplicity and all far zeros, not just zeros in Q. We claim, for all sufficiently large T,

    sum_j P_j^2 <= 201 N.                                     (4)

First retain labels in [T-2,2T+2] and let n_k be their cell occupancies. A fixed Fejer test of Fourier bandwidth 1/2, in the normalization u=(gamma-gamma')L/(2pi), has Montgomery pair sum (13/6+o(1))N on this padded dyad. If two labels are in one cell, |u|<=1/2. Their test value is at least 3/4, and the classical weight W(gamma-gamma')=4/[4+(gamma-gamma')^2] is at least 3/4 for large T. Positivity therefore gives

    sum_k n_k^2 <= 4N

for sufficiently large T. Padding changes N by O_A(L), and does not change the main term. For completeness, the standard dyadic transfer follows by subtracting initial-segment pair formulas at 2T and T with the same L scale. Across a seam, labels within physical distance 1 contribute O_A(L^2); for unit bins at distance d>=1 the sinc envelope costs O(1/(L^2 d^2)), the unit counts cost O_A(L^2), and the number of crossing bin pairs at this lag is O(d). The sum is O_A(log T). The same estimates handle bounded endpoint changes. Logarithmic rescaling preserves Fourier support strictly below 1. This also establishes the dyadic pair input used in Section 6.

For retained labels,

    P_j(local) <= sum_k w_(j-k) n_k,
    w_l = 1/[1+max(|l|-1/2,0)^2].

Here sum_l w_l < 5: w_0=1, w_1=4/5, and for l>=2 use w_l<=1/[l(l-1)]. Discrete Young gives sum_j P_j(local)^2 <=25 sum_k n_k^2 <=100N, even if the j sum is extended to all cells.

For every cell under consideration the omitted labels are at physical distance at least 1/2 for large T. The bridge's unit-count shell estimate, with the harmless changed margin, gives

    P_j(remote) <= C_A b^2 L = O_A(1/L).

This includes the negative zeros and arbitrarily remote positive zeros; the shell bound uses log(2+|gamma|), not a globally constant density. There are O(TL) cells. Hence sum_j P_j(remote)^2=O_A(T/L)=o(N). Applying (u+v)^2<=2u^2+2v^2 proves (4), with slack from 200 to 201. No minimum spacing or pair-correlation conjecture enters.

## 2. Jensen pays for every critical order in a bad cell

Write z/b=zeta and F(zeta)=B(b zeta). It is holomorphic and bounded by 1 in the upper half-plane by the RH canonical product. At a critical point in Q, the ramification positivity argument gives

    1 <= Im zeta < 2,
    dist(Re zeta,{t_gamma}) <= sqrt(3).

Thus any cell containing a critical point has some label at distance less than 9/4 from its center. In particular P_j>=1/7.

Set q_j=x_j+i/2 and f=F'. On H={Im zeta>1/4}, Cauchy's estimate with radius 1/8 gives |f|<=8. At q_j each product factor has negative logarithm at most 4/[1+(t_gamma-x_j)^2], so

    |F(q_j)| >= exp(-4P_j).

Moreover

    F'/F = 2i sum_gamma 1/[(zeta-t_gamma)^2+1].

At height 1/2 the real part of every summand is positive. The nearby label alone gives |F'/F(q_j)|>=1/64. For example its real part is (d^2+3/4)/[(d^2+3/4)^2+d^2], with |d|<9/4; twice this expression exceeds 1/64. Therefore

    |f(q_j)| >= exp(-4P_j)/64.

Map H to the disk by phi_j(zeta)=(zeta-x_j-i/2)/(zeta-x_j). It sends q_j to 0. The whole portion |Re zeta-x_j|<=1/2, 1<=Im zeta<=2 maps inside |phi_j|<=sqrt(10/17)<4/5. Jensen, or the Blaschke zero inequality for f/8, bounds the number of zeros there, WITH orders, by

    [4P_j+log(512)]/log(5/4) <= 256 P_j.

The constant can be checked without numerical logarithms: P_j>=1/7, log(5/4)>=1/5 and log(2)<7/10 give a coefficient at most 481/2<256.

For cells with no critical points the assertion is vacuous. Boundary seams are assigned by a half-open cell convention. Consequently all critical orders in cells P_j>K cost at most

    256 sum_{P_j>K} P_j <= (256/K) sum_j P_j^2
                         <= 51456 N/K.                       (5)

This is a count of all critical points, not only the ones over the small target disk. It is the uniform integrability step missing from a mere exceptional-cell count.

## 3. Small values in good cells are close to a shifted label

For zeta=x+iy in a cell with 1<=y<=2 and P_j<=K, suppose its Euclidean distance to every t_gamma+i is at least epsilon/6. A factor contributes

    -log |(zeta-t_gamma-i)/(zeta-t_gamma+i)|
      = (1/2) log(1+4y/[(x-t_gamma)^2+(y-1)^2]).

There are at most 17K labels with |t_gamma-x_j|<=4. Each contributes at most log(18/epsilon). For the remaining labels, |x-t_gamma|>=|t_gamma-x_j|-1/2 and the contribution is at most 8/[1+(t_gamma-x_j)^2]. Summing yields the convenient weaker bound

    |F(zeta)| >= exp(-64K log(64/epsilon)) = r0.

All sums converge with nonnegative terms, so finite truncation followed by monotone convergence justifies the infinite product estimate. Therefore every critical point in a good cell with |F|<r<r0 is within epsilon/6 of some shifted label.

## 4. Enclose blocks locally, once each

Form maximal blocks in the WHOLE signed label list by linking every adjacent gap shorter than epsilon in scaled units, including zero gaps. Choose a block containing a label within epsilon/6 of a relevant good-cell critical point. This seed label is within 1 of x_j. Such a block has at most 5K labels and lies within distance 2 of x_j. Indeed there are at most 5K labels in [x_j-2,x_j+2]. A chain leaving this interval from the seed would have a first exit, but its preceding at most 5K steps of length less than epsilon have total length at most 5K epsilon<=1/20. This contradicts the required distance at least 1. This first-exit proof also excludes an infinite block.

Let t_- and t_+ be its extreme sites and m its label count. Enclose it in the rectangle

    D_block = (t_- - epsilon/3, t_+ + epsilon/3)
                + i(1-epsilon/3, 1+epsilon/3).

Its boundary stays at distance at least epsilon/3 from EVERY shifted label. Outside labels are separated from the end sites by at least epsilon. The rectangle stays within |x-x_j|<=2 and 2/3<=y<=4/3. Repeating the factor estimate of Section 3, with the tail bounded by 16/[1+(t_gamma-x_j)^2], gives

    |F| >= r0 on boundary D_block.                            (6)

There are exactly m zeros inside, with orders. Distinct block rectangles are disjoint, since their real separation before padding is at least epsilon. Each relevant good critical point lies in its block rectangle by its epsilon/6 proximity. These rectangles depend on the block itself, not on the critical point or on the good cell used to prove (6).

For any regular rho with r<rho<r0, the part {|F|<rho} inside this rectangle is relatively compact there. Every component contains a zero, by the minimum modulus principle. Each is simply connected: a bounded hole cannot contain a pole and the maximum principle excludes a region with modulus greater than rho bounded by that level. Regularity removes boundary pinches. The proper disk map of degree q on such a component has branching q-1. Thus ALL critical orders in this rectangle with |F|<r total at most m-1. This proof applies even when the global component of {|B|<r} is noncompact or leaves Q: (6) prevents these particular small-level pieces from leaving their local rectangle. A regular rho exists because the function has only finitely many critical points in the closed rectangle. The original r need not be regular.

Count each selected block ONCE, not once per cell. Its charge m-1 is exactly the number of its internal adjacent epsilon-short gaps, including ties. All selected blocks lie in the ordinate interval (alpha-Cb,beta+Cb), for an absolute C, because each starts near a point of Q and has scaled diameter at most 1/20. The extra endpoint collars contain O_A(L) labels by the unit-count estimate. Even cutting blocks at the endpoints changes this gap budget by at most O_A(L), not a macroscopic term. Therefore their total charge is at most G_T(pi epsilon)+O_A(L). Combining this with (5) proves (2).

## 5. Limit order and what cannot be concluded

At each fixed K and epsilon, (2) is valid uniformly for every 0<r<r0(K,epsilon) after taking the height limit. Take r down to zero first in the resulting height-first expression, then epsilon down to zero, then K to infinity. This gives (1). Equivalently use the explicit K(r), epsilon(r) above, which are fixed during each height limit. The bounded-Jensen cost removes high potentials as o(N) only in this two-parameter sense. It does not assert such a cost for a fixed potential threshold.

There is no equality claimed in (1). In particular adjacent small gaps need not all have merged at a given r. Nor does an exact-distinct-site bound automatically control C0. Infinitesimal positive gaps can survive the height limit as an extra zero-spacing atom. The construction in ../fiber_slope/README.md, Section 3, is a positive pair-measure relaxation with an extra atom compatible with every restricted Montgomery Fourier test. It is not a zeta process, but explains why little-o is not a consequence of that pair information alone. We do not conclude that RH cannot imply little-o by stronger arithmetic.

## 6. An evaluated classical arithmetic ceiling

For any even nonnegative integrable f with f(0)=1 and Fourier support strictly inside (-1,1), Montgomery gives on this dyad

    (1/N) sum_{gamma,gamma'} f((gamma-gamma')L/(2pi)) W(gamma-gamma')
       -> integral f(u) du + integral |v| hat f(v) dv =: J(f).

Subtract the N self pairs, keeping all off-self ties. Each adjacent gap shorter than a/L supplies TWO different ordered label pairs; these pairs are different for different adjacency edges, even at a repeated site. By continuity at zero, their weights are at least 1-o_a(1)-o_T(1). Positivity gives

    C0 <= [J(f)-1]/2.                                         (7)

Fejer dilation to bandwidth 1 gives J=4/3 and hence 1/6. A slightly better explicit allowed test is as follows. On [-1/2,1/2] put

    h(v)=cos(sqrt(2)v)/[sqrt(2) sin(1/sqrt(2))],
    g(u)=integral h(v) exp(2pi iuv) dv,  f(u)=|g(u)|^2.

One has integral h=1, hence f(0)=1, and hat f is supported on [-1,1]. Apply first f_sigma(u)=f(sigma u), sigma<1, to keep support strictly permitted, and only afterwards let sigma increase to 1. Plancherel and convolution give

    J(f)=integral h(v)^2 dv
           + double_integral |v-w| h(v)h(w) dv dw.

The function h(v)+integral |v-w|h(w)dw has zero second derivative, is even, and is therefore constant. At v=1/2 its value is h(1/2)+1/2, since h is even and integral h=1. Multiplying by h and integrating yields

    J(f)=1/2+cot(1/sqrt(2))/sqrt(2).

This proves (3). The numerical decimal is a floating evaluation; the exact trigonometric expression is the theorem. No optimality claim over all arithmetic methods is made. A stronger actual bound on C0 can replace (3) without changing the geometric proof. No source used here establishes C0=0.

## Inputs, controls, and reproducibility

Inputs: ../peak_branch_bridge/README.md, ../ramification/README.md, ../fiber_slope/README.md, and ../joint_merger_cost/README.md. The first two supply the canonical product, unit counts and ramification positivity. The last two distinguish evaluated classical pair arithmetic from conditional Xu population transfers.

Primary classical source: H. L. Montgomery, The pair correlation of zeros of the zeta function, Proc. Sympos. Pure Math. 24 (1973), 181-193. Public scan: https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/montgomerypcc.pdf . Only Fourier support strictly smaller than 1 is used. Section 6 supplies the explicit cosine-test calculation instead of importing a numerical simplicity proportion.

Run `python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/fixed_radius/check_fixed_radius.py` from the repository root. The stdlib script checks finite potential convolution, factor estimates on block boundaries, the elementary cosine-test integral, exact rational two-site branching orders, a component crossing the top of Q, and adverse controls that fail when the high-potential term or far tails are dropped. `checks.json` is raw stdout and `RUNS.md` separates execution from analytic verification.

Inputs: `../peak_branch_bridge/README.md` and `../ramification/README.md` supply the canonical product, unit counts and ramification positivity. `../fiber_slope/README.md` and `../joint_merger_cost/README.md` distinguish evaluated classical pair arithmetic from conditional Xu population transfers.
