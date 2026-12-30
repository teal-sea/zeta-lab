# What the merger bounds say about density one

**2026-12-30 update:** [contact_price](contact_price/README.md) combines the two proved spatial estimates on the same labels: an explicit all-positive-density penalty `x_1^(5/2)/(4*10^17)`, a globally positive two-kernel price, and the stronger center-count numerical ceiling in its exact stdout. Conditional on the same RH + Young + Xu inputs; no vanishing-density conclusion. The historical baseline below is retained.

The target is to show that almost all zeta-zero labels are simple, and, more strongly, that the density of labels involved in gaps collapsing relative to the mean spacing tends to zero. The work here does not reach either target. Conditional on the inputs below, it gives a height-first adjacent-contact and local branching ceiling of **0.1436296658**, an ordered-contact ceiling of **0.288128641847**, and a corresponding bound for an actual finite-prime two-width energy. These are constant bounds, not little-o estimates or claims of publication, priority or a record.

**The two-width arithmetic problem now has an exact geometric target.** Under these inputs, [moving_strip](moving_strip/README.md) shows that the actual fixed-schedule excess `(Theta_U-N)/N -> 0` is equivalent to `S_T(C)=o(N)` for **every fixed C>0**, where S_T counts critical order in `b <= Im z <= b+4 pi C/(log T)^3`, inside Q. Both height boundaries are included; Q's vertical sides remain open. This also equals vanishing ordered off-self pairs, or adjacent edges, within every fixed multiple of `w=2pi/(log T)^2`. It includes ties and would imply density-one simplicity. It is not equivalent to the stronger height-first zero-atom claim `C0=J0=0`: that claim also excludes slower mean-scale collapse invisible at this schedule. No required vanishing population estimate is proved. The moving-strip result is an ordinary analytic derivation with finite diagnostic controls, not external validation.

## Assumptions and evidence level

Assume RH, the paired Xi product and standard unit counts, restricted Montgomery pair correlation, Xu's fixed-parameter moment identities and evaluated rational dual, and the continuous mollifier estimate with the fixed-support Young adaptation explained in [mean_scale_transfer](mean_scale_transfer/README.md). The arithmetic and geometric transfers already reviewed are used as inputs, not audited again. The new review checks the fixed-Gram refit, common-population unbounded-neighbor budgets, order of limits, two-width application and reverse critical-order comparison.

These are ordinary analytic implications under granted inputs. Exact rational diagnostics are executable evidence for the finite arithmetic and adverse controls, not a proof-kernel verification or an independent upstream proof audit. The source version is [Xu, v3](https://arxiv.org/abs/2611.34546v3), especially Sections 2.2, 3.1, 4 and 6; the continuous mean input is [Young, v1](https://arxiv.org/abs/1002.4403v1). The supplied archive is authenticated below. No upstream code is copied, imported or executed, and no new high-height zero or prime computation is reported.

## 1. Three different costs and the exact-repeat distinction

Put I=(T,2T], L=log T and N equal to its zero-label count, retaining multiplicities. At cutoff a/L define the following three costs:

| Cost | Finite-height definition | Height-first conclusion |
| --- | --- | --- |
| Adjacent contacts C_T(a) | Number of adjacent label gaps <a/L, divided by N; equivalently sum_blocks(m-1)/N for maximal short-gap chains | C0 := lim_(a down to 0) limsup_T C_T(a) <= 0.1436296658 |
| Ordered contacts J_T(a) | N^(-1) sum_i k_i(a), where k_i counts OTHER labels at distance <a/L from label i | J0 := lim_(a down to 0) limsup_T J_T(a) <= R < 0.288128641847 |
| Local branching R_Q(r)/N | Sum of orders of B' at critical points c in Q with |B(c)|<r, divided by N | lim_(r down to 0) limsup_T R_Q(r)/N = C0 |

Here B(z)=Xi(z-ib)/Xi(z+ib), b=pi/L, and Q and its endpoint clearance are exactly those of [peak_branch_bridge](peak_branch_bridge/README.md). Moving its endpoint list to I changes C and its normalizer by o(1), so the C0 in the table is the same quantity. It would not be legitimate to use that bounded endpoint-label correction alone on an arbitrary unbounded ordered-pair cost; [ordered_contacts, Section 2](ordered_contacts/README.md#2-sharp-endpoints-without-deleting-high-cost-labels) uses a positive smooth cover instead.

A chain's mass is not its members' own-neighbor count: three simple sites in a short chain can have counts 1,2,1. An isolated tied triple has counts 2,2,2, adjacent cost 2/N and ordered cost 6/N. More generally an isolated tied m-site contributes m-1 adjacent contacts and m(m-1) ordered contacts. For a double the ordered cost is twice the adjacent cost; this factor two is not universal.

Let s be the distinct-site count and E=N-s. Exact repeats contribute E/N to every C_T(a); they contribute (sum_sites m(m-1))/N to every J_T(a). A pair of distinct simple zeros with L times its gap tending to zero can contribute to the height-first contact limits even though it never contributes to E. Thus neither contact atom is merely the exact-multiple-zero density. The branch identity is R_Q(r)=E+H_Q(r), with H counting nonzero-critical-value order, not distinct critical values.

**Zero versus nonzero atoms, in two sentences.** Each adjacent short edge supplies two ordered contacts, so 2C_T(a)<=J_T(a), which proves J0=0 implies C0=0. Conversely B_i=1_(k_i>=1) has E B<=2C_T(a), and the own-neighbor square budget below gives a uniform bound E k_i^2<=M at sufficiently small fixed a after the height limit, so Cauchy gives J_T(a)<=sqrt(2C_T(a) M) in that limiting sense and hence C0=0 implies J0=0.

This qualitative equivalence does not imply equality of the positive numerical ceilings. The nonsimple-label fraction is at most 2E/N<=2C_T(a); no zero bound for it is proved here.

## 2. The refitted ordered-contact bound

The full derivation and executable rational calculation are in [ordered_contacts](ordered_contacts/README.md) and [check_contacts.py](ordered_contacts/check_contacts.py). Both scalar budgets use the SAME k_i(a), B_i and label-normalized measure, even though their arithmetic witnesses and kernels differ. With

    U = 0.2872593316,
    lambda = 88394823289/50000000000,
    h(k) = 1+lambda(k-1)/2,
    c_t(k) = [1+t(k-1)/2]^2,

one obtains E B h(k)<=U and E B c_t(k)<=V(t) in the stated height-first limits. E B is not an average conditional on being bad. The pointwise kernel payment is D_i>=1+(1-Ca^2)k_i, not 1+k_i-O(a^2) uniformly in an unbounded k_i. Absorbing the resulting a^2 E B k_i term in the linear budget, and using a relative error followed by the L2 triangle inequality for the square budget, avoids any bounded-occupancy or fourth-moment assumption. A fixed positive t bounds the own-neighbor second moment. The smooth positive cover retains the exact list I and all its nonnegative costs; it does not delete a high-cost endpoint collar by ordinary label mass.

The refit is a real cost, not a free change of the optimal witness coefficient. In Xu's notation let A,V,C be the detector means, covariance and covariance with J; write h_q=E q, v_J=Var J, G=V+AA^T and z=C+A h_q. At fixed t, the optimal detector coefficient vector is G^(-1)(A-tz), giving

    V(t) = 1-A^T G^(-1)A -2t(h_q-z^T G^(-1)A)
                                  +t^2(v_J+h_q^2-z^T G^(-1)z)
         = 1-p0+delta(t-t0)^2,
    delta = 4826245010227457178772530978845119244788120650314257
            /719565938065032268342099968000000000000000000000000000.

The fixed formulas agree with Xu (2.3), Lemma 4.3 and Corollary 4.4. The convolution uses precisely g_star from (4.3); the finite Legendre calculation gives 1-A^T G^(-1)A=8/27 and recovers p0 and t0 exactly. Polynomial representers explain why all higher taper entries vanish, not merely a check of two omitted indices. Fix admissible interior exponents and coefficients first; endpoint formulas are limits of fixed admissible data, never a detector whose parameters move with height.

At t=9/5 the paid residual cost is

    V(9/5) = 600015427276530300650354041638695299955093085852828313
              /1998794272402867412061388800000000000000000000000000000
            = 0.30018868653011332092603665652832011... .

With alpha=161000000000/172605176711 and beta=11605176711/172605176711, both positive,

    alpha h(k)+beta c_(9/5)(k)-k
        = beta (9/5)^2 (k-1)(k-2)/4 >= 0  for EVERY integer k>=1.

Consequently the exact ordered ceiling is

    R = alpha U+beta V(9/5)
      = 11045002937887069179405967242189112205718222847308485190167668727
        /38333582066336844471328807400452915200000000000000000000000000000
      = 0.28812864184655439393834594780466374... .

The all-integer factorization, not checking 10,000 integers, controls the infinite tail. A nonnegative population supported at k=1,2 attains the two scalar budgets, so this is their sharp bound at this chosen t. It is not asserted optimal over all real refits or the full arithmetic constraints.

**Why even a quarter in doubles survives.** The scalar law x_1=1/4 and all other bad-label masses zero has J=1/4 and costs 1/4 in both budgets for every fixed t>=0, since min_t V(t)=1-p0>1/4 and U>1/4. It represents N/4 labels in N/8 double sites and the rest singleton, with E/N=C=1/8; this is only a counterexample to forcing little-o from these scalar inequalities, not a proposed zeta configuration or feasibility certificate for the full moment SDP.

## 3. What the actual finite-prime energy gains

Use exactly [two_widths](two_widths/README.md) and its [prime input](two_widths/PRIME_INPUT.md), not a surrogate cluster statistic. Write w=2pi/L^2, Delta=2pi/L, W=[T-Delta,2T+Delta], and U_cut=6L/w; let F_U(s) be the completed logarithmic-derivative expression with the transform cut off at U_cut. The energy is

    Theta_U = (12w/(11pi)) integral_W
                [2 Re F_U(1/2+w+it)-Re F_U(1/2+2w+it)]^2 dt.

Its label form is

    (Theta_U-N)/N
       = N^(-1) sum_(i!=j, |gap|<Delta) r(gap/w)+O(L^(-3)),
    r(x) = 144(x^2+44)/[11(x^2+4)(x^2+9)(x^2+16)].

Subtracting only N removes self-labels, not the off-self ties. A positive Fejer test of strictly interior bandwidth gives O(N) ordered pairs on |gap|<Delta, including ties and arbitrary occupancies. For each fixed epsilon>0, r(gap/w)=O_epsilon(L^(-4)) on epsilon/L<=|gap|<Delta, so the real energy obeys

    limsup_T (Theta_U-N)/N <= J0 <= R,
    limsup_T [12w/(11pi N)] integral_W [2 Re F_U(s_w)-Re F_U(s_2w)]^2 dt
        <= 1+R < 1.288128641847.

This is the exact normalized bound, with R the rational above. It is not an identity between the energy excess and J0. In particular a gap g(T)=1/[L sqrt(log L)] collapses relative to mean spacing, Lg(T)->0, but g(T)/w->infinity, so its overlap tends to zero. A fixed 1/log^2 T width schedule can therefore miss slower collapsing gaps. Proving Theta_U=N+o(N) at that schedule would suffice for density-one simplicity, but would not alone prove C0=J0=0 or zero height-first branching. Neither little-o statement is established here, and enumerating the prime expression up to exp(O(log^3 T)) has not been attempted.

## 3a. Moving-strip interpretation and its remaining input

The quantitative comparisons in [moving_strip, Section 1](moving_strip/README.md#1-uniform-geometric-comparison-on-the-moving-cutoff) hold at fixed potential threshold K with constants independent of height and of the small cutoff. Each sufficiently short positive gap has a Rouche disk with radius O_K(D^2)<D/2, where D is the center's distance to the nearest site. Its real projection is strictly inside that gap, so disks for different gaps are disjoint even for very unequal lengths. Ties are paid separately by boundary order m-1. The reverse comparison charges critical order, not distinct critical values, through bounded-overlap triggering gaps and the Jensen cost 51456N/K.

All signed remote labels remain in the paired logarithmic derivative. Geometric endpoint collars cost O(log T) critical order and edges uniformly in the moving cutoff. Transferring moving ordered pairs between the cleared list and the dyad instead uses the fixed positive-parameter contact-square bound on a padded cover, not endpoint mass alone. For the energy equivalence, the tail beyond M w costs at most J_*r(M), uniformly in height; it vanishes only after M increases. To pass from adjacent edges to ordered pairs requires the same own-neighbor uniform integrability as in Section 1. A potential-square bound alone is insufficient, as the rare-heavy-tie control shows.

The quantifiers are essential: fix K and C or M, take height to infinity, then remove K and M. The gap-to-strip direction tests C=A_K M^2, which explains why a single universal C is not justified. The local argument detects actual gaps; it does not supply their arithmetic disappearance. Existing inputs still give only the moving ceiling limsup S_T(C)/N<=0.1436296658 for every fixed C, not zero. Thus the useful new reduction is a necessary and sufficient geometric test for the fixed-schedule energy, with no claimed improvement of the numerical ceilings or proof of the stronger height-first zero atom.

## 4. Why the reverse branching comparison is valid

See [branch_equivalence](branch_equivalence/README.md). The previously proved upper comparison at fixed K,epsilon is

    R_Q(r) <= G_T(pi epsilon)+51456 N/K+o(N),  r<r0,
    r0 = exp(-64K log(64/epsilon)),  epsilon<=1/(100K),

where G_T=NC_T for the cleared endpoint list. The reverse comparison is

    G_T(pi d)-1005 N/(4K)-O_A(log T) <= R_Q(r),
    0<d<epsilon,  d^2/16<min(r,r0).

Its bad-seed loss counts labels, not just cells: n_j<=5P_j/4 and sum P_j^2<=201N imply the payment 1005N/(4K). Endpoint edges cost O_A(log T). In a good-seeded block the entire joining segment of a gap delta<d has |F|<=delta^2/16, using its TWO endpoint factors; a smaller regular level rho between d^2/16 and min(r,r0) then confines the links in disjoint verified rectangles. Each sublevel component is a proper disk map of degree q and contributes q-1 critical orders. Positive retained adjacency edges form a subgraph of a path on distinct sites; retained ties contribute at most sum(m-1), so together they use at most q-1. Thus neither simultaneous critical values nor multiplicity causes double counting, and no global proper map is assumed.

Taking height first gives equality of the radius and gap limits for limsup and separately for liminf. The same proof after subtracting E at each height identifies nonzero-value critical order with positive adjacent contacts; one must not subtract separate limsups. This does not give a same-cutoff equality or a conclusion along arbitrary r(T).

## 5. Limit order, replay and what remains open

Freeze the arithmetic exponents, tapers, dual, geometric thresholds and finite smooth cover before each height limit. Then shrink the contact cutoff or radius, remove the geometric potential threshold, and take fixed-data approximation and arithmetic endpoint limits as specified in the linked proofs. No estimate uniform in a moving endpoint, mask cost or height-dependent detector is asserted. The energy proof takes T first at fixed epsilon before epsilon decreases to zero.

From the repository root, the new finite diagnostics are portable and stdlib-only:

```sh
python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/ordered_contacts/check_contacts.py
python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/branch_equivalence/check_branch_equivalence.py


```



The [original review execution receipt](ordered_contacts/review_execution.json)
records the earlier contacts and reverse diagnostics. Its archive-selection
experiments describe the original interface, not the public one. The public
optional readers require `XU_SOURCE` explicitly and reject a wrong archive
before parsing. See the [current replay guide](CONTACT_OVERVIEW.md#optional-source-data-checks)
and [public execution evidence](PUBLIC_REPLAY.json). The source is not bundled.

What is still missing is an arithmetic population estimate excluding a positive contact atom, or enough extra joint constraints or quantitatively positive slack to force it away. The available scalar feasible laws explain why the current constants alone cannot do that. The review does not certify the granted preprint computations, establish a convergence rate, or prove density one.
