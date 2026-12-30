# Gap peaks and topological merger radii

Status: ordinary analytic derivation, pending external verification. Numerical checks below are finite floating measurements, not enclosures. No density, priority or public-release claim is made.

## Principal finite comparison

Let X be a nonconstant real-rooted polynomial of degree n, with distinct sites a_1<...<a_s of multiplicities m_i. Fix b>0 and put B(z)=X(z-ib)/X(z+ib). Let M_i be the unique maximum of |B(x+ib)| in (a_i,a_(i+1)). Let r_1<=...<=r_(s-1) be all nonzero upper-half-plane critical-value moduli, with each critical point repeated ord(B') times, including ties. Then, sorting the peaks separately,

    (sqrt(3)/2)^n M_(j) <= r_j <= M_(j),  1<=j<s.       (1)

For s=1 both lists are empty. Multiplicity excess E=n-s is the critical order at value zero, not an additional positive merger radius. No pairing by horizontal position is asserted.

Uniqueness of each peak follows from strict log concavity: each label contributes -4b^2(3d^2+4b^2)/[d^2(d^2+4b^2)^2] to the second derivative of log F_(2b). The first derivative tends to positive infinity at the left endpoint and negative infinity at the right endpoint.

Here is the quantitative ingredient, for d real and y>0:

    f_y(d)=sqrt((d^2+(y-b)^2)/(d^2+(y+b)^2)),
    min_y f_y(d)=sqrt((sqrt(d^2+b^2)-b)/(sqrt(d^2+b^2)+b)),
    f_y(d) >= (sqrt(3)/2) f_b(d).                       (2)

At d=0 the right side is zero. For d!=0 differentiate in y; the minimum is at y=sqrt(d^2+b^2). With u=sqrt(d^2+b^2)/b>=1 the squared ratio to f_b is (u^2+3)/(u+1)^2>=3/4, since 4(u^2+3)-3(u+1)^2=(u-3)^2. Multiplying all n factors proves a barrier on the entire vertical line through each peak.

For completeness the topological counting argument is local in the target but finite in the source. For regular 0<r<1, U_r={|B|<r} is relatively compact in the upper half-plane: |B|=1 on the real axis and B(infinity)=1. Every component contains a zero, by the minimum modulus principle and compactness. Every component is simply connected: a bounded hole cannot contain a pole in the upper half-plane, and the maximum principle excludes a region with |B|>r inside a boundary of modulus r. At a regular level the boundaries are smooth, so there is no pinched-boundary exception. On a component with degree q, the proper disk map has branching q-1 by Riemann-Hurwitz. Consequently

    R(r)=sum_(|B(c)|<r) ord_c(B')=n-k(r),
    H(r)=R(r)-E=s-k(r).                                (3)

All upper critical orders total n-1 (equivalently the disk degree n formula for a finite Blaschke product). Thus there are s-1 nonzero orders; (3) shows each is a merger count, not a handle birth.

Every gap with M_i<r supplies a horizontal segment in U_r connecting its endpoint sites. These edges form a subgraph of a path and are independent: H(r)>=#{i:M_i<r}. Conversely every peak with (sqrt(3)/2)^n M_i>=r gives a full vertical barrier, separating sites to its left and right. Thus k(r)>=1+#{i:(sqrt(3)/2)^n M_i>=r} and

    #{M_i<r} <= H(r) <= #{(sqrt(3)/2)^n M_i<r}.          (4)

Limits of regular levels from either side give (1), including simultaneous critical moduli and repeated critical points. One must not count distinct critical values instead of critical order.

Sharpness: X(t)=(t^2-d^2)^m, d^2=8b^2. The sole nonzero upper critical point is 3ib, of order one, even when m>1. The zero-value critical order is 2m-2. Its modulus is (1/2)^m while the sole peak is (2/3)^m, so their ratio is (3/4)^m=(sqrt(3)/2)^n. This makes the base sqrt(3)/2 sharp uniformly in degree; it does not assert an optimal constant separately for every odd degree. The upper constant 1 is approached as d/b tends to zero. There is only one nonzero order for this two-site example, not m copies.

## RH-conditional local comparison, with a boundary margin

Assume RH, the even paired canonical product for Xi, and the following explicit form of its standard unit-count bound. There are A>=1 and T_0 such that the signed zero labels obey

    #{gamma in [u,u+1]} <= A log(2+|u|) for every real u.    (5)

Increasing A incorporates bounded heights. A is an input constant, not a numerically evaluated zeta constant here. Put L=log T, b=pi/L and require T>=T_0 and L>=max(2,pi). Choose alpha in [T-1,T] and beta in [2T,2T+1] satisfying dist({alpha,beta},labels)>=c/L, for a fixed c>0. Such choices exist, for example for c=1/(48A), by deleting intervals of length 2c/L around the O(AL) labels in the padded endpoint windows. Let Q=(alpha,beta)+i(0,2b), and count only sites strictly between alpha and beta. Write N for their total multiplicity, s for their distinct count, E=N-s, and M_i for their s-1 complete gap peaks of F_(2b)(x)=|Xi(x)/Xi(x+2ib)|.

For x in [alpha,beta], two consequences of (5), with deliberately loose constants, are

    #{|gamma-x|<1} <= 6AL,
    sum_(|gamma-x|>=1) 1/(x-gamma)^2 <= 20AL.             (6)

The second sum includes all signed labels. In shells k<=|x-gamma|<k+1, the count is at most 2A[3L+log(k+1)]. Use sum k^-2<=2 and sum log(k+1)/k^2<=4, so the resulting bound is at most 20AL for L>=2. These inequalities also follow by integrals over the decreasing tails. They do not use minimum spacing.

For 0<=y<=2b, -log f_y(d)<=4b^2/d^2 when |d|>=1. On the top edge every factor f_(2b)(d)>=1/3. On a vertical side the unrestricted minimum in y of each near factor is at least

    q(c)=(c/pi)/(sqrt(1+(c/pi)^2)+1)>0.

Put q_0=min(1/3,q(c)), K_0=80A+6A log(1/q_0), and K=100A. The bottom modulus is one. Equations (5)-(6) and the canonical product therefore give the uniform bounds

    |B(z)| >= T^(-K_0) on boundary Q,
    |B(x+iy)| >= T^(-K) F_(2b)(x), 0<=y<=2b.           (7)

For the second inequality apply (2) to the at most 6AL near factors, while the far factors cost at most 80A b^2 L in their logarithms. Relative to F_(2b), discarding its nonpositive far logarithms only improves the comparison. The total loss is at most [6A log(2/sqrt(3))+80A]L<100AL. No infinite power of sqrt(3)/2 is taken. For the boundary estimate the near losses are 6AL log(1/q_0), with the same far loss. Compact convergence of the paired product justifies passage from finite logarithmic sums; all the loss sums are nonnegative and summable. This is precisely where localization avoids the infinite-degree obstruction.

Let 0<r<T^(-K_0) be a regular value of |B| in the closure of Q. Then U_r intersect Q is relatively compact in Q, has finitely many components, and each contains a site zero. The same maximum/minimum principles and proper-map argument used above apply to these components, entirely inside Q. In particular

    R_Q(r)=sum_(c in Q, |B(c)|<r) ord_c(B')=N-k_Q(r),
    H_Q(r)=R_Q(r)-E=s-k_Q(r),
    #{M_i<r} <= H_Q(r) <= #{T^(-K) M_i<r}.             (8)

If s=0 both U_r intersect Q and R_Q(r) are empty and H_Q(r)=0; the gap counts are empty. If s=1, H_Q(r)=0. Boundary avoidance prevents both escape to infinity and a path around a vertical gap cut. The proof uses no enumeration of global inverse sheets and no global finite degree for Xi. Regular radii exist arbitrarily near every radius in this interval: there are finitely many critical points in the closed rectangle. At a critical radius one uses one-sided counts or limits, not ordinary regular-level monodromy. Simultaneous values and a critical point of order q contribute q, exactly as in the finite formula.

## A concrete consequence at specified very small radii

The unit count yields an actual conditional exclusion, not just another definition of E. At the midpoint of a gap of length delta, every label is at distance at least delta/2. Applying (6) to h=2b gives

    M_gap >= exp(-3AL log(1+(4b/delta)^2)-40A b^2 L).   (9)

Fix any eta>0 and let r_*=exp(-L^(1+eta)). Suppose

    L^eta >= 280A,  L^eta > K_0,  L>=max(2,pi).

Define delta_*=4 sqrt(2) b exp(-L^eta/(12A)). For every complete gap with delta>=delta_*, equations (7) and (9) give a barrier at least r_* throughout Q. Indeed delta>=delta_* implies log(1+(4b/delta)^2)<=L^eta/(6A), since L^eta/(6A)>=log 2; the negative logarithm of the barrier is then at most L^(1+eta)/2+140AL<=L^(1+eta). Thus for every regular 0<r<r_* the components cannot cross any such gap, and

    0 <= H_Q(r) <= #{positive complete gaps delta<delta_*}. (10)

Equivalently, all contaminating mergers at those radii are confined to maximal consecutive-site blocks joined internally by positive gaps shorter than delta_*. Different blocks are separated by gaps at least delta_*, and no component can cross such a separator. This is a geometric confinement plus a count, not a positional matching of sorted critical values to sorted gaps. For eta=1/2 the exceptional cutoff is b exp(-const sqrt(log T)), smaller than any logarithmic power but subpower in T. For eta=2 it is b exp(-const (log T)^2), and r_*=exp(-(log T)^3). Constants and the large-height requirements are explicit in terms of the standard input A and endpoint clearance c. One may also take r=r_* itself when regular: the strict U_r convention still leaves an equality barrier intact.

Consequently E<=R_Q(r)<=E+K_small(r) with the explicit tiny-positive-gap count in (10). A bound on that count alone is not a bound on E. Neither (5) nor RH bounds the number of such tiny positive gaps by o(N), and neither gives an arithmetic upper bound for R_Q(r). No new simplicity proportion follows. Unlike a global disk argument, (8)-(10) survive the tract to imaginary infinity because (7) isolates the entire source rectangle below the chosen target radius.

## Numerical checks and scope

`check_bridge.py` uses standard-library rational polynomial arithmetic for two identities, including the higher critical order example with sites -sqrt(44/5),0,sqrt(44/5) and masses 5,1,5. Its reduced critical polynomial is exactly 11(z^2+21/5)^2, so the upper nonzero critical point has order two. A distinct-value count would miss one merger. Floating peak and critical-root computations test six finite configurations, including unequal masses, a close pair, and symmetric simultaneous moduli. The two-site sharp equality is checked at masses 1,2,5. Ninety factor-grid checks include the equality location. Two deliberately false controls are required to fail. These finite computations do not check actual Xi values or the uniform analytic extension; the latter is the written derivation (5)-(10), pending external verification.

Reproduce from the repository root with Python and only the standard library:

    python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/peak_branch_bridge/check_bridge.py

The bounded run is expected under five seconds, one core, below 600 MB; the arithmetic does not verify upstream analytic inputs. `checks.json` is captured stdout. `RUNS.md` records execution and corrections separately from the analytic claims.

## Pinned inputs

The predecessors are ramification/README.md and fractional_variation/README.md. Their respective mechanisms are the finite disk branching identity and the unique gap peak plus unit-shell potential estimate.
