# Population slack from the actual Section 6.6 kernel

## Outcome

Under exactly the RH, Young fixed-support adaptation, Xu fixed-parameter arithmetic identities and evaluated compressed rational dual granted in ../MERGER_DENSITY.md and ../mean_scale_transfer/README.md, the adjacent merger and isolation ceilings improve strictly and simultaneously:

    C0 <= Cstar = 19150622106696131607763/133333333333569052862104
               < 0.1436296657999671,
    P0 <= 2 Cstar < 0.2872593315999342.

Here P0 is the height-first limit of the fraction of labels in nonsingleton short-gap blocks. The exact gain over U/2 is

    2744610027206878027/83333333333480658038815000000000
      = approximately 3.29353203e-14.

This is a very small mathematical strict improvement, not a practical precision claim, density one, an external verification, or a literature comparison. The premises are granted, not re-audited. The new analytic argument is an ordinary conditional proof; the one-dimensional numerical premise has a directed exact integer-interval certificate. No source ancillary code was executed.

The improvement targets the entire population. It is not inferred from selected numerical zero configurations. Pair-to-single interactions are nonnegative extra slack, but their prevalence is not established by this argument. They are not included in the numeric improvement.

## 1. Preserve the correct dual payment

Set U=2872593316/10^10, lambda=88394823289/50000000000. At each zero label let D_H be the full nonnegative kernel sum for the Section 6.6 witness. For k_i(a) other labels in the sharp dyad within a/log T, including ties, set B=1_(k>=1), h(k)=1+lambda(k-1)/2. The lower-sign constraint in the same full compressed Gram argument gives

    E B [1+lambda(D_H-2)/2] <= U+epsilon+O_epsilon(a)+o_T(1).   (1)

Its decomposition is

    1+lambda(D_H-2)/2
      = h(k) + (lambda/2)[D_H-(k+1)].                        (2)

The unused payment is lambda/2, not lambda, and its kernel is H, not Section 7's g_star. More precisely, the bracket in (2) is the sum over labels outside the self and k contacts, plus sum_contacts(K_H-1). The latter is bounded below by -c a^2 k. Its expectation can be absorbed as in ordered_contacts. We never charge all of D_H as extra on top of h(k).

For bounded consecutive groups of size r>=2, the SAME integrand is instead written as

    1+lambda(r-2)/2 + (lambda/2)(D_H-r).                    (3)

This is an exact reallocation of (2), not a second payment for contacts. In particular interactions outside a group but inside the original contact set are transferred out of h(k) when using (3). No assertion that D_H-r is the unused own-neighbor slack is made. This regrouping is what permits a clean all-population proof without incorrectly substituting block size for own-neighbor count.

As in mean_scale_transfer Section 5, at fixed even K>=4 partition every long short-gap block into consecutive groups of sizes between K/2 and K, leaving shorter blocks unchanged. All nonsingleton labels remain bad. Put

    P=E B, G=(number of nonsingleton groups)/N,
    Cg=P-G, H=E B[1+lambda(r-2)/2].

Then 0<=C_T(a)-Cg<=2/K, P is unchanged, and G<=Cg. Every group has diameter at most Ka/log T. Internal kernel contributions are r-O_K(a^2) at each label. The given Young estimate controls detector leakage on precisely B, so the proof of (1) is unchanged by grouping. The uniform moment and positive smooth-cover provisions in ordered_contacts remain in force.

## 2. A new exact kernel certificate

The source is Xu v3 Section 6.6, text lines 1361-1365, not Section 7:

    g(z)=1-(4639/25000) Leg_2(2z)+(6847/100000) Leg_4(2z)
           -(2811/100000) Leg_6(2z)+(1861/100000) Leg_8(2z)
           -(67/5000) Leg_10(2z)+(13/1250) Leg_12(2z),
    F(x)=integral_{-1/2}^{1/2} g(z) exp(2 pi i x z) dz,
    K_H(x)=F(x)^2.

The extension of g is zero outside that interval. Orthogonality gives integral g=1. The source convention is K_psi(x)=K_H(psi x), with psi<1 fixed before height tends to infinity.

The exact checker establishes, with A=16 and b=10^(-12),

    K_H(x)+K_H(y)+K_H(x+y) >= b,   x,y>=0, x+y<=A.          (4)

Consequently the left side is at least b(1-(x+y)/A) for all nonnegative x,y. It may of course be larger.

Here is the complete coverage mechanism. Write the coefficient list as c_0,...,c_6. The Legendre transform identity gives

    F(x)=sum_m c_m (-1)^m j_(2m)(pi x),
    j_0(t)=sin(t)/t, j_1(t)=sin(t)/t^2-cos(t)/t,
    j_(l+1)(t)=(2l+1)j_l(t)/t-j_(l-1)(t).

All evaluations use integer intervals with denominator 10^65 and outward rounding. Pi is enclosed by Machin's identity with alternating rational arctangent tails. Trigonometric Taylor series after exact interval argument reduction have explicit factorial remainder bounds. Derivatives use j_l'=j_(l-1)-(l+1)j_l/t and j_0'=-j_1.

Since |Leg_l|<=1 on [-1,1], g>=1-sum_(m>=1)|c_m|>1/2. For 0<=x<=1/2 the whole cosine integrand is nonnegative, and restricting to |z|<=1/4 gives F(x)>1/8. Also |F''|<6, since |F''|<=pi^2 sum|c_m|/3<6. On each one-dimensional interval, midpoint F and F' with this second-derivative remainder either certify |F|>=eta=10^(-6), or are subdivided. At bounded depth, all unclassified intervals are merged into 16 boxes. Their rational endpoints are in stdout.json. Every sum of two boxes meeting [0,16] is then evaluated directly with intervals; the smallest verified |F| lower bound is greater than 4.44e-6, hence greater than eta. If x,y,x+y all had |F|<eta, the first two would lie in boxes and their sum could not. This proves (4). Existence, uniqueness and simplicity of individual roots are not needed. This is finite analytic root exclusion, not a sampled two-dimensional grid or a plot-based claim.

## 3. Disjoint payment and the population inequality

Choose two labels in each nonsingleton group and one representative center in the group. In the mean-spacing coordinate ell*gamma/(2 pi), list the G N representative centers in order. Apply (4) to consecutive triples. An adjacent group pair occurs at most twice, and a next-nearest group pair at most once. Thus assigning half of every triple inequality to the sum of unordered group-pair kernel values never spends an unordered edge more than once. Two chosen labels on each side give eight directed label interactions per unordered group pair. All are between different groups. Ties between groups cause no failure: K_H(0)=1 and the labels remain distinct. All omitted interactions are nonnegative.

The sum of two-gap spans is at most twice the total representative span. The latter is at most psi*T*ell/(2 pi)=(psi+o(1))N. Boundary triples cost O(1). The selected edges number O(N); moving their endpoints from the representatives to the chosen labels changes their total by O_K(a)N because the kernel has bounded derivative. The baseline internal-group error is O_K(a^2)N. Therefore

    E B(D_H-r) >= 4 b (G-2/A)_+ - O_K(a)-o_T(1).           (5)

The positive part is legitimate because the external sum itself is nonnegative up to the vanishing internal error. At fixed psi<1 replacing 2 psi/A by 2/A weakens the assertion. This avoids endpoint dependence in the packing threshold.

For sharp dyads, first perform this argument on fixed macroscopic subintervals for a fixed smooth square weight. Its variation there is arbitrarily small. Selected edges have bounded kernel value and O(N) cardinality, so the variation error is O(variation)N, not a high-occupancy mass deletion. There are finitely many subinterval boundaries, each losing at most two representative triples. Then take height, subdivision, and cutoff limits in the order below. Use the fixed positive smooth cover of ordered_contacts Section 2 to remove weights. All retained costs are nonnegative. This step neither discards an unbounded-cost endpoint collar nor assumes bounded occupancy.

Combining (1), (3), (5), and then taking the prescribed limits yields

    H + e(G-1/8)_+ <= U,       e=2 lambda b.               (6)

There are two exact population comparisons. For every integer r>=2,

    r[1+lambda(r-2)/2]-2(r-1)
       = (r-2)(lambda r/2-1)
       >= v(r-2),             v=3 lambda/2-1>e,

and

    r[1+lambda(r-2)/2]-r
       =lambda r(r-2)/2 >= mu(r-2),  mu=3 lambda/2.

Summing gives H>=2 Cg+v(Cg-G) and H>=P+mu(P-2G). Since u -> (u-1/8)_+ is 1-Lipschitz and G<=Cg and G<=P/2,

    H+e(G-1/8)_+ >= 2 Cg+e(Cg-1/8)_+,
    H+e(G-1/8)_+ >= P+e(P/2-1/8)_+.

No hypothesis of a positive fraction of exact doubles is inserted. Large groups pay their excess, and small groups pay their interactions, on the same population. This is why merely constructing triples of doubles is unnecessary. Sending K to infinity gives the simultaneous conditional theorem

    2 C0+e(C0-1/8)_+ <= U,
    P0+e(P0/2-1/8)_+ <= U.                               (7)

As U/2>1/8, solving the increasing piecewise-linear function gives

    Cstar=(U+lambda b/4)/(2+2 lambda b),  P0<=2 Cstar.

The factor-two changed control in the checker rejects doubling the payment. The strict comparison is against exactly U/2 from the granted baseline, with U intentionally rounded as in that baseline, not an unverified external number.

## 4. Limits and relation to J0 and the actual energy

Fix admissible arithmetic parameters, the compressed dual approximation, K, smooth weights and their finite partition before the height limit. Take T to infinity, then the contact radius a down to zero and the fixed weight partition errors to zero. Then K tends to infinity and the arithmetic approximation errors tend to zero through fixed admissible data. The fixed kernel H and certificate (4) persist at the endpoint; small fixed-data approximation errors are charged on O(N) selected edges before removing them. The 2/K merger loss vanishes last. No rate relating T and a or uniform estimate for height-varying detectors is used. Monotonicity transfers the bounds to every vanishing sequence a(T), as in mean_scale_transfer.

Thus isolation 1-P0 improves strictly, adjacent merger C0 improves strictly, and the same C0 bound transfers to the height-first local critical-order limit in MERGER_DENSITY. We have not proved a stronger explicit ordered-contact ceiling: keep

    2 C0 <= J0 <= R=0.2881286418465543939383459478... .

A smaller upper bound for C0 alone does not lower J0's upper bound. With precisely Theta_U, w=2 pi/(log T)^2, and the finite prime cutoff of ../two_widths, the already granted transfer therefore still gives

    limsup_T (Theta_U-N)/N <= J0 <= R.

It would be incorrect to insert 2 Cstar as that energy ceiling: clusters larger than two have more ordered contacts. Neither improvement establishes Theta_U=N+o(N), J0=0, C0=0, or density-one simplicity. Slow mean-scale collapsing gaps remain distinct from that fixed width schedule.

## 5. Counterpressure: surrounding simple zeros and little-o

For pure double groups at site density d, (5) gives external payment at least 4b(d-1/8)_+. This is positive at the old extremal density U/2, and exactly accounts for the strict improvement. For d<=1/8 this particular certificate supplies zero. A larger-span certificate A would lower the threshold to 2/A, but no such interval-wide certificates beyond A=16 are claimed here. Positivity of this H kernel does not by itself prove a quantitative pair-to-single overlap: a single simple site can sit at a zero of F relative to one double. To force a population payment from simple sites, one needs either joint geometric control of several offsets or a separately proved prevalence estimate. No equality-face exclusion for every possible arrangement is supplied.

Even if a future argument proved some strictly positive extra payment at each d>0, that alone would not force little-o. The arithmetic bound has the positive residual U, not zero; one would need a quantitative payment making the total cost exceed U at EVERY d>0, or additional constraints. The executed control d=1/8 obeys the augmented inequality strictly because 2d=1/4<U. This is a counterexample to deriving little-o from (7), not a divisor satisfying all arithmetic moments and not a counterexample about zeta. Pair-to-single interactions are a remaining source of potential improvement, not an established free payment.

## 6. Execution and evidence

Run from the repository root:

    taskset -c 0 python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/neighbor_slack/check_slack.py

The recorded successful run additionally imposed resource.RLIMIT_AS=600 MiB. stdout.json is actual raw stdout, not reconstructed example output. It records 2,136 adaptive interval nodes, all 16 potential-root boxes, their sum-exclusion margin, the exact new bound and gain, and rejection of the changed dual-factor control. The successful arithmetic checks use Python stdlib only. A replay is byte-compared in execution.json. This is execution of our own certificate, not independent analytic review or upstream verification.

Development failures are preserved here: the first version applied argument reduction to an overly wide initial interval and failed its |u|<4 guard; the next version timed out at 120 seconds because depth 34 over-resolved all small-value neighborhoods. The successful version uses midpoint derivative enclosures and bounded depth 18. An initial successful eta=10^(-7) certificate was superseded by the stronger eta=10^(-6) certificate recorded here. No failure was converted into a claimed enclosure.
