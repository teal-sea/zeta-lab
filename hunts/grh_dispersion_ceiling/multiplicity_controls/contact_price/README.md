# Combined contact price: no blind distance or slope

## Conditional theorem (2026-12-30)

Assume RH, the sampled-detector transfer derived here from Young's continuous second moment and the granted Xu v3 fixed-parameter moments and evaluated dual, exactly as in `../mixed_neighbors` and `../contact_environment`. The upstream analytic inputs are assumed, not rechecked. All expectations use the SAME normalized dyadic zero-label list, including multiplicity. Put p=x_1, J=sum k x_k, and

    R=alpha U+beta V(9/5), gamma=beta (9/5)^2/4,
    Htail=sum_(k>=3) (k-1)(k-2)x_k.

Use the exact alpha,beta,lambda, profiles and residual V recorded in mixed_neighbors. This integration proves

    W(x)=alpha lambda K_H(x)/2+beta (9/5) K_star(x)
          >= 10^-14/(1+x^2)^2   for EVERY real x,               (1)
    W(x)>=3/10^6 for |x|<=27/10.                              (2)

Consequently, for every common height-first subsequential population,

    J+gamma Htail+F(p)<=R,                                    (3)
    F(p)=max{p^(5/2)/(4*10^17),
              (3/10^6)(p-d)_+,
              (3/10^6) max(0,Q_fixed(p))},
    d=8521399928/36668084375,
    Q_fixed(p)=(7/500)[p mu-sqrt(p(1-p)V_env)],
    mu=317055/8192, V_env=26629374775/58720256.

The MAX is essential: these are alternative lower bounds on ONE exterior payment, not three disjoint expenses. At p=0 set F=0. For every fixed p>0 its first term is strictly positive, including exact symmetric doubles and zero transverse slope. There is no uniform assertion for a density p(T) tending to zero.

A stronger numerical consequence than the fixed-incidence cut follows from the second term and the square-only bound. With c2=361/100, q=1-2/c2, r=2V(9/5)/c2, m=3/10^6,

    J <= R_price=(q R+m r+m q d)/(q+m).                       (4)

The verified bound is R_price = 0.2881285195842096... < 0.288128519585,
with exact rational in stdout.json. Its saving against the supplied unrounded
same-t comparator is greater than 1.22244*10^-7. The actual finite-prime energy
of ordered_contacts therefore obeys

    limsup (Theta_U-N)/N <= J0 <= R_price,
    limsup Theta_U/N <= 1+R_price.

This is strictly below the SAME t=9/5 comparator evaluated with the supplied unrounded Xu bracket. It is not a claim about the best all-t refit, literature priority, or an unconditional theorem.

## 1. One population, one exterior account

Retain the two exterior sums in mixed_neighbors (1) on the own-count mask B. Multiplying their respective budgets once by alpha,beta gives

    J+gamma Htail+E[B sum_exterior W(d_ij)]<=R.              (5)

Exterior excludes self and ALL close contacts. For k=1 it excludes precisely self and the sole partner. We lower-bound only these k=1 rows and discard all other nonnegative exterior terms. Targets remain ALL labels, including outside the center dyad; the granted full-kernel sign budgets already retain these targets. No assertion identifies a nonpartner as a singleton. The same directed pair may legitimately enter the two separately priced source budgets once each, but its resulting W cost cannot then be spent twice in (3).

## 2. Global interval and tail proof

On [0,1/2], both transforms are >=1/4 by positivity of the even profiles and the cosine integral. On [1/2,32] the checker imports only directed interval definitions and the transform/derivative primitives, never sibling main routines. Adaptive midpoint Taylor enclosures with |f''|<6 certify the SUM of the weighted squares. Every accepted interval is contiguous with the next; all of [1/2,32] is covered, including the small neighborhood near 10. Separate coverage of [1/2,2.7] proves (2). These are interval certificates, not sampling or an enumeration of roots.

For the unbounded tail put r=pi*x,z=r^-2. If the Legendre coefficients are a_n, integration by parts on (1/2) integral_-1^1 sum a_n P_(2n)(u) cos(r u) du terminates, since the profile is polynomial. The kth endpoint derivative is

    D_k=sum_(2n>=k) a_n (2n+k)!/[2^k k! (2n-k)!].

Evenness cancels opposite endpoint contributions and gives exactly

    f(x)=P(z) sin(r)/r+Q(z) cos(r)/r^2,
    P_j=(-1)^j D_(2j), Q_j=(-1)^j D_(2j+1).

Let M have rows (P_H,Q_H),(P_star,Q_star). For x>=32, 0<=z<=1/(9*32^2). The checker bounds each polynomial by its constant term plus/minus the absolute coefficient remainder on that WHOLE interval. It encloses det M strictly below -1/10 and ||M||_F^2<100. Both weights exceed 1/10. For v=(r sin r,cos r), ||v||^2>=1 since r>=1, and

    W >= min(weight) det(M)^2 ||v||^2/(||M||_F^2 r^4)
      >=10^-5/r^4 >=10^-7/(1+x^2)^2.

Here pi^4<100; evenness covers the negative tail. The compact floor 10^-14 completes (1). A determinant crossing inside the compact is irrelevant: a zero determinant need not be a common transform zero. The tail certificate does not extrapolate a sampled determinant sign.

## 3. All positive densities: explicit p^(5/2) price

Apply contact_environment to the k=1 mask at fixed density p>0 with h=sqrt(p)/10 and t_env=h^2/20 (distinct from the source t=9/5). These real parameters are admissible fixed data; rational approximation and continuity give the same weak bound if rational data are desired. Its exact scaling gives

    mu_h=(7/10)/h^3-1/h >=(69/100)/h^3,
    V_h=(591/1400)/h^4-1/h^2 <=(66/100)^2/h^4.

Therefore p mu_h-sqrt(p(1-p)V_h)>=(3/5)p/h^3, and

    Q(p;h,t_env)>= (3/25)p/h >=sqrt(p).

The incidence radius satisfies A^2=500/(pi^2 p)<56/p, so 1+A^2<=57/p. Every counted exterior incidence costs at least 10^-14/(1+A^2)^2. This yields the first term of F, since 57^2<4000. There is no blind distance: all sufficiently distant targets still have an explicit positive weight, and the density-dependent minorant brings enough targets into a finite radius.

Order of limits matters. Fix p, h, radius and the compact cover BEFORE height. At admissible source exponents approaching their endpoint, W converges uniformly on that fixed compact. Transfer a floor with epsilon slack there and then take the endpoint. No global tail estimate uniform in endpoint parameters is needed. The global endpoint bound merely selects an explicit compact floor for each fixed p. Shrink the contact radius after height so the partner contributes O(eta^2); then take fixed-data endpoints. Extract p along common subsequences, not as separate limsups.

## 4. Distinct centers, not just incidence

For the fixed witness h=4/25,t_env=7/2000, A<2.7. Apply the SAME centered-mask inequality to the SUBMASK of k=1 rows having NO further target within 2.7. Its incidence is zero, so its subsequential mass s satisfies

    s mu <=sqrt(s(1-s)V_env), hence s<=d=V_env/(mu^2+V_env).

Thus at least (p-d)_+ distinct label centers have an exterior target within 2.7, with no occupancy cap. At p=1/4 their fraction among selected labels is 1-4d>0.0704. Charging one target per such row proves the second term of F. The full fixed-mask incidence independently gives Q_fixed; it is monotone wherever positive (for p<1/2 compare the derivative against the positive-branch condition; for p>=1/2 it is immediate). In particular Q_fixed(1/4)>0.0063, rigorously checked by squaring a positive rational gap. This alone yields a payment 1.89*10^-8 for p>=1/4, while p<1/4 uses J<=r+qp. The center-count intersection (4) is stronger.

For (4), intersect J<=r+qp with J<=R-m(p-d)_+. The crossing p*=(R+md-r)/(q+m) lies in (d,1). Equivalently combine the two inequalities with u=q/(q+m),v=m/(q+m). The new prices alpha'=u alpha,beta'=u beta+2v/c2 satisfy alpha'+beta'+um=1 and alpha' h(2)+beta' c2=2. For every integer k>=3 their slack is the nonnegative combination of gamma(k-1)(k-2) and

    c_t(k)-c2*k/2=(k-2)[t^2*k/4-(1-t/2)^2/2]>=0.

This analytic factorization, not a finite count cutoff, proves the infinite tail. The polynomial coefficient identities are also checked exactly.

## 5. Sharp signed moments: endpoint care

The signed minorant cannot be transferred by discarding a small endpoint-label collar: degrees are unbounded. Here is the precise smooth-cover route for the granted fixed-data first and ordinary/Hermitian second moments. Freeze ell at the global dyad scale and form D with ALL targets. For every fixed tap, replacing its log scale by ell changes the fixed compact-frequency coefficients by O(1/log T) in the granted L2 norm (approximate the Lipschitz spline by fixed smooth coefficients first). It does not change the label population. Use a finite nonnegative smooth partition of unity equal to one on the sharp dyad and supported in an eta enlargement, as in ordered_contacts §2.

Apply the first moment and the NONNEGATIVE centered square (D-mu)^2 to that SAME partition and normalization. Smooth moment formulas give the variance V_env, including the ordinary moment E J_w^2=o(1); replacing it by E|J_w|^2 is incorrect. All excess terms outside the dyad are retained for the square, giving an upper bound (1+O(eta))V_env, sufficient for centered-mask Cauchy. To remove the signed first-moment excess, cover the two proportional collars themselves by fixed nonnegative smooth majorants of total mass O(eta); their first/centered-square moments bound the signed excess by Cauchy, tending to zero. This uses a moment estimate on the collars, not merely their label counts. Riemann-von Mangoldt fixes the normalizations. Take height first with each finite cover frozen, then eta down to zero. This gives E D=mu+o(1) and limsup E(D-mu)^2<=V_env on the sharp normalized labels, exactly what (3) needs; no unjustified square retention equality is required. The Fejer cell-square lag-bin bound and the summable real-space envelope from contact_environment retain the full outside-dyad target sum throughout.

## 6. Evidence and limits

Replay from repository root:

    python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/contact_price/check_price.py

The checker is stdlib-only; it imports local interval/pricing definitions as explicitly granted, not upstream code or sibling main checks. stdout.json is raw final output, execution.json records actual exit and resource usage. Compact and tail certificates, exact scalar dual, signed square-root guards and five adverse assertions run on one core under 630 MiB. Recurrence/polynomial overlap checks are diagnostics; the tail identity is justified by the terminating integration-by-parts derivation, not these finite points. No independent analytic reviewer or proof kernel was run.

Positive cost does NOT imply vanishing density when the residual budget is positive. For example p=J=1/4 remains comfortably below (3)'s upper budget with its small payment. No nonpartner-to-singleton inference, unconditional claim, external novelty or globally optimized bound is claimed. The original arithmetic obstruction remains: an estimate excluding every positive contact population is still missing. Historical baseline files remain unchanged except a dated synthesis pointer.

## Every-refit scalar comparison

The [reader overview](../CONTACT_OVERVIEW.md#why-changing-t-alone-cannot-recover-this-gain) gives an exact population that passes all the old scalar t-budgets but violates this ceiling. Run `python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/contact_price/check_scalar_comparison.py` from the repository root and compare [captured output](scalar_stdout.json). The completed-square argument covers every real t with the fixed profiles; it does not claim optimality over other kernels or all moment information.
