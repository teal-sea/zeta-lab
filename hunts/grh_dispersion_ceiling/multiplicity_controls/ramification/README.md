# Branching of the shifted completed-function ratio

## Outcome and evidence

A finite real-rooted polynomial gives an exact boundary detector: its shifted ratio has no critical points in 0 < Im z < b, and the critical divisor on Im z = b is precisely the multiplicity excess. Above that line, critical points localize near the original roots on a square-root scale. Counting all branching over a target disk gives an upper bound on repeated labels without first supplying their coordinates. It overcounts sufficiently close distinct roots, with an explicit quadratic transition radius.

These are ordinary derivations below, not proof-kernel results or externally reviewed results. The executable supplies exact rational identities and Rouche inequalities, plus floating continuation and discriminant winding on eight finite cases. No density or novelty claim. No signed average displacement is used.

## 1. Finite statement and proof

Let b > 0 and X(t) = c product_a (t-a)^{m_a}, with c nonzero real, finitely many distinct real a, m_a positive integers, and degree n >= 1. Define

    B(z) = X(z-ib)/X(z+ib)
         = product_a ((z-a-ib)/(z-a+ib))^{m_a}.

There is no cancellation between numerator and denominator. B has degree n as a map of spheres, zeros a+ib of order m_a, poles a-ib of order m_a, and |B| < 1 on the upper half-plane. At a point other than these zeros and poles,

    B'(z)/B(z) = 2ib sum_a m_a / ((z-a)^2+b^2).                 (1)

Write z=x+iy. The real part of each summand without 2ib is

    m_a ((x-a)^2+b^2-y^2) / |(z-a)^2+b^2|^2.                 (2)

For 0 < y < b it is strictly positive, so B' cannot vanish. For y=b and x not a root, it is again strictly positive. At z=a+ib the denominator of B is nonzero, so B(z)=(z-a-ib)^{m_a} H(z), H(a+ib) != 0. Thus B' has order exactly m_a-1 there. Consequently

    sum_{Im z=b} ord_z(B') = E := sum_a (m_a-1) = n-s,

where s is the number of distinct sites. In particular, absence of boundary branching is equivalent to simplicity. A simple zero is not a critical point. The constant-polynomial case is excluded because its derivative vanishes identically.

**Quantitative consequence above the boundary.** If B'(x+iy)=0 and y>b, then

    dist(x, support X)^2 <= y^2-b^2.

Otherwise every term in (2) would be positive. With y=b+h this gives a root within sqrt(2bh+h^2) of x, or

    h >= sqrt(b^2+dist(x,support X)^2)-b.                     (3)

Equality holds exactly when every site is in {x-q,x+q}, q=sqrt(y^2-b^2)>0, and the total multiplicities at the two sites are equal. Necessity follows because the real parts are all nonnegative and must all vanish; the remaining imaginary parts are opposite constants times the two masses. Sufficiency follows by substitution in (1). Thus no strict version holds for all finite polynomials. This is a geometric localization, not a uniform minimum spacing.

An optional nonuniform isolation estimate makes that limitation explicit. At a site a of multiplicity m let g be its distance to the other sites and S_a=sum_{c!=a} m_c/(c-a)^2. If a nonzero critical point is z=a+ib+v with |v|=r<=g/2, then (1) and the two factors in each denominator imply

    m <= 4 S_a r(2b+r).

Hence r >= sqrt(b^2+m/(4S_a))-b. For a single-site polynomial S_a=0 and there is no such critical point. Neither g nor S_a is bounded uniformly here.

## 2. A target disk counts branching without a guessed zero list

Fix 0<r<1 with no critical value on |w|=r. Put U_r={z: |B(z)|<r}. For the finite polynomial, U_r is a bounded subset of the upper half-plane: |B|>=1 in the lower half-plane and B(infinity)=1. Each connected component contains at least one zero, by properness or the minimum modulus principle. Each is simply connected. Indeed a bounded hole would lie in the upper half-plane and have |B|=r on its boundary, whereas B is holomorphic throughout the hole; the maximum principle forbids |B|>r inside. Regularity of the level excludes pinched boundary exceptions.

On component j the map to |w|<r is proper of degree n_j. The disk form of Riemann-Hurwitz gives total branching n_j-1. Equivalently, its single boundary circle maps with degree n_j, and continuation around |w|=r permutes the n_j sheets in one cycle. Summing over k components,

    R(r) = sum_{|B(c)|<r} ord_c(B') = n-k
         = n - number_of_cycles(boundary_monodromy).          (4)

Every zero has critical value zero when repeated, so E<=R(r). If L_rep counts all labels at repeated sites, then

    L_rep = sum_{m_a>=2} m_a <= 2E <= 2R(r).                  (5)

The factor two is attained by doubles. R is an upper bound, not an identification of repeats. For each fixed finite polynomial R(r)=E for all sufficiently small positive regular r; the allowable r depends on its nonzero critical values and has no uniform positive lower bound over real-rooted polynomials.

One may instead choose a bounded source region Omega in the upper half-plane with B' nonzero on its boundary. The argument principle counts C_Omega=wind(B'(boundary Omega),0), including multiplicities. The excess at sites whose a+ib are inside Omega is <= C_Omega and their repeated labels are <=2 C_Omega. This uses a contour and function evaluation, not proposed zero coordinates. Poles would need subtraction outside the upper half-plane. Turning a sampled winding into a rigorous count requires an arithmetic error bound and a nonvanishing bound along the entire contour, not just at mesh points.

## 3. Exact adversarial family and the transition

Take X(t)=t^2-d^2, d>=0. Direct differentiation gives

    B'(z) = 4ib (z^2+b^2+d^2) / ((z+ib)^2-d^2)^2.

The upper critical point is c=i sqrt(b^2+d^2), simple even at d=0. Set s=sqrt(b^2+d^2). Its critical value is

    rho = B(c) = (s-b)/(s+b) = d^2/(s+b)^2.

The other critical value is 1/rho when d>0. For d=0 the upper critical value is zero and the lower one is infinity. The boundary gap and transition scale are exactly

    Im c-b = d^2/(s+b),
    rho ~ d^2/(4b^2) as d/b tends to zero.

Thus the square-root localization (3) is sharp. For d>0, the inverse equation is

    (1-w) z^2 - 2ib(1+w) z - (b^2+d^2)(1-w) = 0,
    Delta(w) = 4[d^2(1-w)^2 - 4b^2w].                       (6)

For 0<r<1, continuation around w=r exp(i theta) is the identity when r<rho and a transposition when r>rho. At r=rho the loop hits a critical value and ordinary continuation is not defined. When d=0, Delta=-16b^2w, so every such circle is a transposition. A fixed positive r cannot separate an exact double from every close distinct pair. This is an exact topological ambiguity at fixed radius, not merely a floating precision problem.

For rational checks choose b=1, u rational in (0,1), d=2u/(1-u^2), s=(1+u^2)/(1-u^2), rho=u^2. The script tests u=1/1000 and 1/1000000 at rho/4 and 4rho, and holds r=1/10000 fixed for the exact double, the tiny split and a changed separation u=1/10. The latter must change the permutation back to identity. A critical-endpoint input, w-radius one and an intentionally wrong permutation are rejected.

**Infinity matters.** At w=1 the leading coefficient in (6) vanishes. There is one finite solution z=0 and one solution at infinity, not a lost sheet. In general B(z)=1-2ibn/z+O(z^-2), so infinity is unramified and its value is 1; the inverse polynomial loses its leading degree there. At w=infinity one must use the reciprocal target chart and count poles with their local orders. Formula (4) deliberately stays inside r<1. The finite rational map has total spherical branching 2n-2, but discarding a pole, a sheet at infinity or a repeated critical point would invalidate that count.

## 4. RH-conditional analytic consequence for Xi

Assume RH and the usual even canonical product for X(t)=xi(1/2+it):

    X(t)=X(0) product_{gamma>0} (1-t^2/gamma^2)^{m_gamma},
    sum_{gamma>0} m_gamma/gamma^2 < infinity.

These standard analytic inputs, not numerical zero tables, are hypotheses of this extension. Symmetric finite products converge locally uniformly, and the series in (1), now over all signed real ordinates, converges absolutely and locally uniformly away from its poles: the tail is O(sum m_gamma/gamma^2). The ratio has no poles in the upper half-plane. The positive real-part proof therefore passes directly to the limit. Conditional on these inputs:

* B_b' has no zeros in 0<Im z<b.
* Its zeros on Im z=b are exactly gamma+ib, of order m_gamma-1.
* Every critical point x+i(b+h), h>0, has a zero ordinate within sqrt(2bh+h^2) of x. The inequality is strict for Xi because its infinitely many distinct sites cannot all lie at two endpoints.
* The nonuniform isolation estimate of section 1 remains valid with the convergent S_a. It supplies no height-uniform numerical radius.

The finite source-contour bound in section 2 also remains valid, if the contour and its arithmetic nonvanishing are established. Selected finitely many relatively compact components of {|B_b|<r} that have regular boundaries give proper finite-degree disk maps and satisfy the corresponding finite version of (4)-(5). Compactness, finite degree and boundary regularity must be proved, not inferred from RH.

**The global target-disk theorem does not automatically extend.** Xi has infinitely many zeros. More decisively, along the positive imaginary axis, with s=y+1/2 and y tending to infinity,

    B_b(iy)=xi(s-b)/xi(s+b)
           =(s/(2pi))^(-b) (1+O_b(1/s)) -> 0.

This follows from the functional equation, the gamma ratio asymptotic and zeta(s+-b)->1. Thus zero is an asymptotic value. Every disk about zero has a noncompact inverse component containing an imaginary-axis tail, even though its finite zeros still lie on Im z=b. A global finite-sheet covering and a finite permutation of all Xi sheets cannot be assumed. The polynomial proof at infinity does not survive this limit.

## 5. What can be counted and what remains open

The new object counts critical multiplicity and sheet cycles. The boundary critical divisor is exactly excess, a regular finite disk counts an upper bound on excess, and source contours bound repeated labels in their enclosed region. All can be formulated without feeding guessed zero coordinates into the observable.

What is missing for zeta is an arithmetic upper bound for these critical counts with controlled contours, tails and boundary margins. Neither RH nor the geometric strip proof gives that bound, a uniform nonzero critical-value separation, a finite global inverse degree, or a new proportion of simple zeros. The nearby simple pair is not eliminated by topology at a fixed target radius. Recovering exact excess by shrinking a radius is nonuniform and still requires evaluation precision and exclusion of critical values on the loop.

## Reproduction

Run from the repository root with the available Python interpreter:

    python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/ramification/check_ramification.py

The executable needs only the Python standard library. Inputs and Rouche guards are exact fractions. Root continuation and winding are floating measurements, cross-checked against the exact guard; they are not interval enclosures. `checks.json` is captured stdout. Budget: eight loops of 2048 quadratic evaluations, expected under five seconds, one core and well under 600 MB.  The ordinary arguments in this README have not received independent review.
