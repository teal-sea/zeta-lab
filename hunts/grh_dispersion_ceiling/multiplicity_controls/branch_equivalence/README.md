# Height-first branching equals near-gap loss

Status: ordinary analytic derivation from the geometric and potential estimates in `../fixed_radius/README.md`, under their RH and restricted Montgomery hypotheses. Not independently refereed or kernel checked. The executed finite diagnostic checks selected identities and counting mechanisms, not the asymptotic hypotheses. No novelty claim.

## 1. Objects and joined theorem

Use exactly the even paired canonical product Xi, L=log T, b=pi/L, endpoint choices alpha,beta, Q=(alpha,beta)+i(0,2b), and N from `../peak_branch_bridge/README.md`, the section headed "RH-conditional local comparison". In particular all zeros are real ordinate labels under RH, multiplicity is retained, the standard signed unit-count bound has a fixed constant A, and the endpoints avoid labels by c/L for a fixed c>0. Define

    B(z)=Xi(z-ib)/Xi(z+ib),
    R_Q(r)=sum_{c in Q, |B(c)|<r} ord_c B',
    G_T(a)=#{adjacent multiplicity-label gaps in (alpha,beta) < a/L}.

Ties count as zero gaps for every a>0. Critical points count with orders, not distinct critical values. Assume the fixed-radius input estimates, in scaled coordinates z/b=zeta, with F(zeta)=B(b zeta):

* For unit cells with centers x_j meeting (alpha/b,beta/b), the full signed-label potentials P_j=sum_gamma [1+(gamma/b-x_j)^2]^(-1) satisfy sum_j P_j^2<=201N for sufficiently large T.
* For K>=1 and 0<epsilon<=1/(100K), put

      r0(K,epsilon)=exp(-64K log(64/epsilon)).

  A maximal epsilon-block in the whole signed multiplicity-label list that is seeded within distance 1 of a good center P_j<=K has at most 5K labels, is contained in |x-x_j|<=2, and has scaled diameter at most 1/20. Its rectangle

      D=(t_- - epsilon/3,t_+ + epsilon/3)
                           +i(1-epsilon/3,1+epsilon/3)

  has |F|>=r0 on its boundary and exactly its block's labels as zeros. These statements include exclusion of infinite blocks. Distinct block rectangles are disjoint.
* The already derived upper comparison is

      R_Q(r)<=G_T(pi epsilon)+51456N/K+o(N),   0<r<r0.       (U)

These are the estimates proved in Sections 1 through 4 of `fixed_radius`, not additional arithmetic conjectures. They include all remote signed zeros. That source derives the moment estimate using only RH, the standard unit counts and the restricted Montgomery pair theorem.

The block lemma does not require the seed to be a critical point. A seed within 1 of x_j has at most 5K labels available in [x_j-2,x_j+2], since each contributes at least 1/5 to P_j. A first exit would require travel at least 1, whereas those labels permit travel at most 5K epsilon<=1/20. This excludes escape and an infinite chain, and bounds the block diameter by 1/20. On its padded rectangle the distance to every shifted label is at least epsilon/3. The near-factor and tail calculation of `fixed_radius`, Section 4, therefore gives the same r0 barrier with the same good center. This verifies the general good-seed version used below, rather than silently restricting it to critical-point seeds.

**Quantitative reverse comparison.** For every fixed K,epsilon as above, every fixed r>0, and every fixed d satisfying

    0<d<epsilon,       d^2/16<min(r,r0(K,epsilon)),           (D)

one has

    G_T(pi d) - (1005/(4K))N - O_A(log T) <= R_Q(r).        (L)

The endpoint constant can also depend on the fixed unit-count and endpoint conventions. There is no uniform height threshold in varying K,epsilon,d. For 0<r<r0 one convenient simultaneous choice is

    d=min(epsilon/2, 2 sqrt(r)).

Then (L) and (U) give a two-sided comparison at fixed parameters. This is not a same-cutoff equality.

**Joined theorem.** For either choice sigma=limsup or sigma=liminf in the height variable,

    lim_{r downarrow 0} sigma_{T -> infinity} R_Q(r)/N
      = lim_{a downarrow 0} sigma_{T -> infinity} G_T(a)/N. (E)

All outer limits exist by monotonicity and the bounds above. Equality for liminf does not require the limsup and liminf to agree. No regularity assumption on r, global properness assumption, or finite global inverse-sheet hypothesis is needed.

## 2. Bad seeds and endpoint payment

Work entirely in scaled coordinates. Count an adjacent edge of G_T(pi d) by its left multiplicity label. First delete every edge whose left label is within 3 of either scaled endpoint alpha/b,beta/b. There are O_A(L) such edges: each removed left label lies in a fixed bounded physical endpoint window, and the unit-count estimate bounds that window by O_A(L). This also covers ties and any half-open cell seam convention.

Assign each remaining left label to its unit cell. If that cell is bad, P_j>K, delete the edge. For the occupancy n_j in this cell, each label contributes at least 1/(1+1/4)=4/5 to P_j. Hence

    n_j <= (5/4) P_j,
    #{deleted bad-seed edges}
       <= sum_{P_j>K} n_j
       <= (5/(4K)) sum_j P_j^2 <= (1005/(4K))N.           (1)

Only one adjacency edge is charged to a left label, even at a site with high multiplicity. Counting bad cells alone would not prove (1). The quadratic potential and its first-moment tail are essential.

Every retained edge has its left label in a good cell and length <d<epsilon. Both endpoints therefore lie in one whole-list epsilon-block. That block is good-seeded in the precise sense of the input lemma. Select each such block once. Its rectangle lies in Q: the seed label is more than 3 from the endpoints, its center is within 1/2 of the seed, and the entire rectangle is within horizontal distance 2+epsilon/3 of the center. Its vertical range lies strictly between 0 and 2. There is positive slack since 1/2+2+epsilon/3<3. Thus every critical point counted below is actually in the requested open Q, not merely in a padded version.

## 3. Two endpoint factors force every short link

For endpoints t and t+delta with 0<delta<d, let zeta=t+s+i, 0<=s<=delta. The two endpoint factors of the upper-half-plane product obey

    |F(t+s+i)|
      <= [s/sqrt(s^2+4)] [(delta-s)/sqrt((delta-s)^2+4)]
      <= s(delta-s)/4 <= delta^2/16 < d^2/16.            (2)

All other factors have modulus at most one. Compact convergence of the canonical product justifies keeping just these two factors. This estimate holds on the WHOLE horizontal joining segment, not just at a gap peak. If delta=0, both labels are the same shifted zero and their link is already present at value zero. Repeated endpoint sites only improve (2).

Choose one regular number rho with

    d^2/16<rho<min(r,r0).

There are finitely many selected rectangles at each fixed height. F' has finitely many zeros in their compact closures, since F is holomorphic on a neighborhood and nonconstant. Consequently one rho works for all rectangles by avoiding a finite list of critical-value moduli. Neither the originally requested r nor the number d^2/16 has to be regular. Each retained positive link lies in {|F|<rho}, including its endpoints.

## 4. Local proper maps, independent links, and ties

Inside a selected rectangle, |F|>=r0>rho on the boundary. Its sublevel set {|F|<rho} has compact closure in the rectangle. Every component contains a zero, by applying the minimum modulus principle to 1/F if it has no zero. Each component is simply connected: a bounded hole would have boundary modulus rho; the maximum modulus principle would place its interior in {|F|<=rho}, and the strong principle would force it into the same sublevel component, a contradiction. At a regular level the analytic boundary is smooth and has no pinches. Compactness and regularity give finitely many boundary curves and components.

On any component U the map F:U -> {|w|<rho} is proper of degree q, the number of its zeros with multiplicity. The disk proper-map branching formula gives

    sum_{c in U} ord_c F' = q-1.                         (3)

To check independence of the links without losing multiplicity, make a graph with one vertex per distinct zero site in U, giving that vertex its original label mass m. Retained positive-gap edges join distinct adjacent sites and form a subgraph of a path. Thus if U contains v distinct sites, the number p of those edges in U is at most v-1. At a site of mass m the number of retained tie edges is at most m-1, including when some of its left labels were deleted as bad seeds. Therefore

    retained links in U <= p + sum_sites(m-1)
                        <= (v-1)+(q-v)=q-1.             (4)

Every retained positive edge belongs wholly to one U by (2), and every retained tie belongs to the component of its zero. Summing (4) and (3), first across components and then across the disjoint selected rectangles, counts all retained links without counting any critical order twice. All those critical points have |F|<rho<r and lie inside Q. Combining the retained-link count with (1) and the endpoint loss proves (L).

This never uses the topology of a global sublevel component. A global component at the original level r can be noncompact, cross Q, or join other blocks. We count instead the compact pieces at the smaller regular rho, where the verified rectangle boundaries prevent any escape. Simultaneous critical moduli and critical points of higher order cause no exception to (3). They are counted with their full orders. The intermediate rho strictly below r also handles a critical point whose modulus is exactly r: it is not used by the lower proof, as required by the strict definition of R_Q(r).

## 5. Both limit envelopes

For sigma equal to limsup or liminf, write A_sigma(r)=sigma_T R_Q(r)/N and C_sigma(a)=sigma_T G_T(a)/N. These are nondecreasing functions of their arguments. Taking the same sigma on both sides of (L) or (U) is valid because the errors are deterministic constants plus o(1).

Fix K,epsilon, then take any r>0 and choose d satisfying (D). Equation (L) implies

    A_sigma(r) >= C_sigma(pi d)-1005/(4K)
               >= C_sigma(0+)-1005/(4K).

Let r decrease to zero and then K tend to infinity, choosing any allowed epsilon for each K. This proves A_sigma(0+)>=C_sigma(0+). For the reverse direction, fix K and any allowed epsilon. Equation (U) holds for every sufficiently small fixed r, giving

    A_sigma(0+) <= C_sigma(pi epsilon)+51456/K.

At fixed K let epsilon decrease to zero, then let K tend to infinity. This proves the reverse inequality and (E). Every height limit is taken before changing a cutoff or potential threshold. No assertion about a cutoff r(T) or a rate of convergence in height is inferred.

## 6. Exact repeats, positive contacts, and numerical corollaries

Let s_T be the distinct-site count and E_T=N-s_T. For every r>0,

    R_Q(r)=E_T+H_T(r),   H_T(r)=nonzero-value critical order in Q,
    G_T(a)=E_T+J_T(a),   J_T(a)=positive adjacent gaps <a/L.  (5)

The first identity holds because a site of multiplicity m contributes exactly m-1 to B' at value zero; no other critical point has value zero. The second keeps all multiplicity labels, not just distinct-site adjacency. The proof in fact gives (L) and (U) after subtracting E_T at each height. Therefore the SAME argument yields, for either sigma,

    lim_{r downarrow 0} sigma_T H_T(r)/N
       = lim_{a downarrow 0} sigma_T J_T(a)/N.            (6)

This is stronger than subtracting separate limsups, which is not generally valid. Infinitesimal positive gaps may survive the height limit even if E_T=0 at every height. Thus (E) is not identification with the exact repeat fraction. Proving lim_{a downarrow 0} limsup_T J_T(a)/N=0 would remove all positive-contact contamination, making the height-first branching excess over E_T vanish. Coupled with E_T=o(N), it would give a zero height-first branching density. Neither (E) nor the restricted pair input proves either population statement.

The fixed-radius cosine-test ceiling transfers directly:

    lim_{r downarrow 0} limsup_T R_Q(r)/N
      <= cot(1/sqrt(2))/(2 sqrt(2))-1/4.

Separately, IF the arithmetic transfer in `../mean_scale_transfer/README.md` is correct with all its stated Xu moments, rational-certificate normalization and Young fixed-support extension, it gives

    lim_{a downarrow 0} limsup_T G_T(a)/N <= 0.1436296658,

and hence the same upper bound for the left side of (E). To identify its dyadic block loss with our G_T(a), use sum_blocks(m-1)=number of internal short adjacency edges. Moving (T,2T] to (alpha,beta) changes only O_A(L) labels and edges in the bounded endpoint windows, with N changed by O_A(L). This corollary is conditional on that separate arithmetic derivation, not an independent verification or an unconditional decimal claim.

## 7. Diagnostic and evidence

Inputs read: `fixed_radius/README.md`, `mean_scale_transfer/README.md`, and `peak_branch_bridge/README.md`.

Run from the repository root:

    python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/branch_equivalence/check_branch_equivalence.py

`stdout.json` preserves actual stdout. The stdlib diagnostic uses exact rational arithmetic for the endpoint-factor inequality, two-site critical values and threshold inclusivity, cell-tail payment, and independent-link counts with repeats. Changed adverse cases deliberately reject dropping the multiplicity mass, using a distinct-value count, improving the segment constant from 1/16 to 1/64, or omitting the bad-seed payment. These are finite checks of proof mechanisms. They do not verify the infinite canonical product, the asymptotic Montgomery theorem, the Xu arithmetic transfer, or the full analytic proof independently.
