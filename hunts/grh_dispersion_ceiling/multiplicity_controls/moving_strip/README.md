# The actual moving quadratic strip

## Outcome and assumptions

There is a necessary and sufficient moving-strip test for the actual finite-prime excess, not just for exact multiplicity. The local geometric part needs RH, the paired Xi product, the unit-count bound, and the restricted Montgomery input used in `../fixed_radius/README.md`. The equivalence with energy also uses uniform integrability of local ordered contacts. This is supplied by the fixed positive-parameter square budget in `../ordered_contacts/README.md`, with exactly its Xu fixed-moment and continuous-mollifier inputs. No clustering conjecture or rate of any height limit is added.

Evidence: ordinary analytic derivation, pending external verification. The companion executable checks exact finite identities, quantitative inequalities and changed controls. It does not check the infinite product or the source arithmetic, and is not a proof-kernel verification. No external review was run.

Put L=log T, b=pi/L, w=2pi/L^2, eta=w/b=2/L. Use B(z)=Xi(z-ib)/Xi(z+ib), F(z)=B(bz), labels t_i=gamma_i/b, and Q_scaled=(alpha/b,beta/b)+i(0,2), with alpha,beta chosen as in `../peak_branch_bridge/README.md`. Define

    S_T(C) = sum ord_z F', z in Q_scaled,
                         1 <= Im z <= 1+C eta^2.

Both horizontal boundary levels are included. The vertical sides retain Q's open convention. For fixed C and large T the upper level is below 2. At height 1, a site of multiplicity m contributes exactly m-1. Let N count labels between alpha and beta. Replacing this N by the dyadic N changes normalized quantities below by o(1).

With the source inputs stated above, the following are equivalent:

1. (Theta_U-N)/N tends to zero, with the exact finite prime expression, cutoff U=6L/w and widths w,2w of `../two_widths/README.md`.
2. For every fixed M>0, the number of ordered off-self label pairs at distance at most M w is o(N).
3. For every fixed M>0, the number of adjacent gaps at most M w, including zero gaps, is o(N).
4. For every fixed C>0, S_T(C)=o(N).

The proof requires all fixed C. A universal geometric replacement by one C is false, as the finite controls show. In physical B-coordinates the strip is

    b <= Im z <= b + C w^2/b = b + 4 pi C/L^3.

Its thickness is not w, b eta, or a fixed target-value radius. The correspondence is quadratic in the gap.

This is a fixed-width-schedule equivalence, not a proof of the stronger height-first zero-atom claim C0=J0=0. The latter implies these four vanishing conditions, but they do not conversely exclude gaps with w << gap << 1/L. For example gap=1/[L sqrt(log L)] has vanishing overlap r(gap/w) while collapsing relative to mean spacing. Vanishing excess would imply density-one simplicity through the retained off-self ties, but neither vanishing statement is established here. The genuine missing input is disappearance of the short-gap population at this schedule, not the local quadratic location estimate or the bounded contact-square budget.

## 1. Uniform geometric comparison on the moving cutoff

Write G_T(delta) for adjacent scaled gaps of length at most delta, counting ties. There are absolute constants a_0,a_1, and for each fixed K>=1 constants A_K,D_K and s_K>0 such that, for 0<s<s_K,

    G_T(delta) <= S(s) + a_0 N/K + o(N),
                           if A_K delta^2 <= s,                 (G1)
    S(s) <= D_K G_T(A_K sqrt(s)) + a_1 N/K + o(N).              (G2)

Here S(s) counts 1<=Im z<=1+s. Constants and thresholds depend on K but NOT on T, s or delta. Thus these are usable at s=C eta(T)^2 and delta=M eta(T), without guessing convergence rates. Endpoint errors are uniform in these small cutoffs. One may take a_0=1000 and a_1=51456 with the potential normalization below; A_K,D_K are deliberately not optimized.

Tile scaled ordinates by length-one half-open cells with centers x_j. Set

    P_j=sum_all_signed_labels 1/[1+(t_i-x_j)^2].

The fixed-radius argument supplies sum P_j^2<=201N for large T. Its disk Jensen argument bounds every critical order in a cell with 1<=Im z<=2 by 256P_j. Hence critical orders in cells P_j>K cost at most 51456N/K, not merely an exceptional-cell count. Also n_j<=2P_j, so labels in those cells cost at most 402N/K. The latter pays every adjacent edge whose left label is in a bad cell. All sums keep multiplicity and remote signed labels.

### Critical point forces a second nearby label

At z=x+i(1+h), let u=x+ih. Off the site zeros,

    H(u)=F'(z)/F(z)
        =sum_i [1/(u-t_i)-1/(u+2i-t_i)].                       (H)

The paired series and its derivatives converge locally. At an H-zero with h>0, its imaginary part gives

    h sum_i 1/[(x-t_i)^2+h^2]
      =(2+h) sum_i 1/[(x-t_i)^2+(2+h)^2] <= c K               (5)

in a good cell and for h<=1. Ramification positivity gives a nearest label with d_0^2<=2h+h^2. Together these imply

    c_K h <= d_0^2+h^2 <= 4h,
    |d_0|/[(d_0)^2+h^2] >= c'_K/sqrt(h)                      (6)

once h is small enough depending on K. In particular d_0 cannot be zero. For example any bound cK in (5) yields the lower bound on |d_0| by requiring h<=1/(2cK).

There are O(K) labels with |x-t_i|<=1. Suppose all except the chosen nearest label have |x-t_i|>A sqrt(h). Their contributions from the first fractions in the REAL part of (H) total at most O(K)/(A sqrt(h)). The near second fractions total O(K). Keep the FAR fractions paired: for |x-t_i|>1,

    |1/(u-t_i)-1/(u+2i-t_i)| <= c/[1+(x-t_i)^2],

uniformly for sufficiently small h. Their total is O(K). First choose A=A(K) large enough to beat the nearest real contribution in (6), then choose h small enough that the O(K) remainder cannot cancel it. This contradicts H=0. Thus a second label lies within A(K)sqrt(h) of x. The two labels give an adjacent gap of length at most 2A(K)sqrt(h). Repeated labels are separate labels here.

For h=0 the only critical points are site zeros of order m-1, so a zero gap supplies the same trigger. For s sufficiently small the selected short gap lies within a fixed bounded enlargement of the critical point's cell. A gap can trigger only a bounded number of these cells. Jensen bounds critical order in each good cell by 256K. Choose one triggering gap per occupied good cell and charge it at bounded overlap. This proves (G2), with D_K=O(K). Counting distinct critical values would not prove it.

### Each short positive gap supplies a critical point

Take consecutive distinct sites a<a+d with d small and left endpoint in a good cell. On this interval define

    R(x)=Re H(x)=sum_i 4/[(x-t_i)((x-t_i)^2+4)].

Every summand has strictly negative derivative,

    R'(x)=-sum_i 4(3(x-t_i)^2+4)
                       /[(x-t_i)^2((x-t_i)^2+4)^2].          (7)

R goes from positive infinity to negative infinity. It has a unique zero x_0. Put D=dist(x_0,{t_i}), so 0<D<=d/2, A=-R'(x_0), and J=Im H(x_0). The whole gap remains in a bounded enlargement of the good cell, giving

    c/D^2 <= A <= C_K/D^2,
    0<c <= J=sum_i 2/[(x_0-t_i)^2+4] <= C_K,
    |Im H'(x_0)|<=C_K,
    sup_{|v|<=D/2} |H''(x_0+v)| <= C_K/D^3.                 (8)

For the last two estimates keep far tails paired. For near terms use O(K) labels and distance at least D/2. For the lower bound on A retain one nearest label in (7). For the positive lower bound on J retain that same label, using D<=1.

Set r=8J/A. Then r<=C_K D^2. If d is sufficiently small depending only on K, r<D/2 and Taylor's formula gives, on |v|=r,

    |H(x_0+v)+A v|
       <= J + C_K r + C_K r^2/D^3 < A r.                    (9)

Indeed Ar=8J, J is bounded below, r=O_K(D^2), and r^2/D^3=O_K(D). Rouche therefore gives exactly one H-zero, counted with order, in this disk. The disk is free of sites. There are no F'-zeros with 0<Im z<1 or on Im z=1 away from sites, by the positivity lemma. Thus this zero has h>0 and h<=C_K d^2.

The disk's real projection lies STRICTLY inside (a,a+d), since r<D/2. Disks for different positive gaps are consequently disjoint even when their lengths are extremely unequal. Zero gaps are paid separately by boundary order m-1 at their site. A good positive gap supplies one order, not one order per endpoint multiplicity. After enlarging A_K, all good adjacent gaps of length <=delta are accounted for in S(A_K delta^2). Bad left-label edges cost at most 402N/K. This proves (G1).

### Endpoints and quantifiers

Use the entire signed divisor in the local analysis, but count complete gaps in the finite interval. Triggering gaps for (G2) can leave it only within physical O(b) of its ends. Their labels cost O_A(L), by the unit-count bound. The shift from (T,2T] to (alpha,beta) has physical width at most one at each end. The critical orders in these collars also cost O_A(L): sum P_j over their cells is O_A(L), by summing the integrable cell kernel over nearby labels and using the remote shell estimate, then use 256P_j. Thus the same o(N) endpoint error applies to both directions, including ties on a cut.

For moving ordered-pair windows, endpoint-label mass alone is not enough. At each fixed M, every changed pair has a label in a physical width-one endpoint collar containing O_A(L) labels. Apply (12) on a fixed padded cover, as supplied by ordered_contacts: Cauchy bounds the changed incident-pair count by O(sqrt(N L))=o(N), uniformly once Mw<a_*/L. This justifies using the cleared list in (2) and the dyadic list in (10). The energy tail is still controlled by (J) on the original dyadic list, not by deleting that collar at its full Delta cutoff.

Fix K, C or M FIRST. Then eta(T) eventually meets s_K and every small-gap threshold used above. To infer strip vanishing from gap vanishing, apply (G2) at s=C eta^2 and then send K to infinity. Conversely apply (G1) at delta=M eta and s=A_K M^2 eta^2, use the test for this fixed C=A_K M^2, and then send K to infinity. There is no height-varying K inside an arithmetic theorem and no exchange of height-first limits.

## 2. Ordered energy versus adjacent edges

Let e_T=(Theta_U-N)/N. The exact two-width identity is

    e_T=N^(-1) sum_{i!=j, |gamma_i-gamma_j|<Delta}
                    r((gamma_i-gamma_j)/w)+O(L^-3),
    Delta=2pi/L,
    r(x)=144(x^2+44)/[11(x^2+4)(x^2+9)(x^2+16)].             (10)

Keep all off-self ties, with r(0)=1. This r is positive and decreasing in |x|, and r(x)=O(x^-4). The input (J) in ordered_contacts gives at most J_*N ordered pairs with |gap|<Delta. Hence the portion |gap|>M w costs at most J_*r(M)N, uniformly in T. It tends to zero as M tends to infinity, not automatically at a fixed M.

For each fixed M, positivity gives

    r(M) P_T(M)/N <= e_T+O(L^-3),                            (11)

where P_T(M) counts ordered off-self pairs with |gap|<=M w. The matching upper bound is e_T<=P_T(M)/N+J_*r(M)+O(L^-3). These prove energy equivalence with (2) using only RH and (J).

The further input needed to pass from edges to ordered pairs is mild uniform integrability. A sufficient form, furnished by ordered_contacts Section 1 at any fixed positive t, is: for some fixed a_*>0 and all sufficiently large T,

    N^(-1) sum_i k_i(a_*)^2 <= B_* < infinity,
    k_i(a)=#{j!=i: |gamma_i-gamma_j|<=a/L}.                  (12)

The source uses strict inequalities. Choose a smaller a_* than its bound's cutoff, so our closed moving windows lie strictly inside it. Source limsup estimates allow B_* to be enlarged to an eventual finite bound. No numerical evaluation of B_* is needed.

For Mw<a_*/L, let g_T(M) be the number of adjacent gaps <=Mw. The number of labels with a partner at this cutoff is at most 2g_T(M): in each nonsingleton short-edge block, m<=2(m-1). Every adjacent edge supplies two distinct ordered pairs, also for ties. Thus

    2g_T(M) <= P_T(M),
    P_T(M)/N <= sqrt(2 B_* g_T(M)/N).                       (13)

The second inequality is Cauchy-Schwarz, with k_i(Mw)<=k_i(a_*), on the partner-incidence mask. This proves (2) iff (3). One can weaken (12) to uniform integrability of k_i(a_*): truncate at H to obtain P_T(M)/N<=2H g_T(M)/N+tail(H). Bounded first moments or the potential second moment alone do NOT suffice. The equivalence is not being asserted for arbitrary real divisors with only those weaker hypotheses.

For an explicit fixed-parameter comparison, (G1), (10) and (13) give

    e_T <= sqrt(2B_*[S_T(A_K M^2)/N+a_0/K+o(1)])
                         +J_*r(M)+O(L^-3).                 (14)

Conversely (G2) and (11) give, with q=A_K sqrt(C),

    S_T(C)/N <= D_K[e_T+O(L^-3)]/[2r(q)]
                                      +a_1/K+o(1).         (15)

These inequalities track every loss. They give a vanishing bound if the moving counts vanish; they do not supply a rate for those counts. The threshold in (14) depends on K and M, which is exactly why all fixed C are tested.

## 3. What the count can actually be bounded by now

A useful unconditional-on-Xu ceiling follows from localization alone. At a critical point with h<=C eta^2, a label has d^2<=2h+h^2. Its single factor bounds the whole product by

    |F| <= sqrt((d^2+h^2)/(d^2+(2+h)^2))
         <= sqrt(2h+2h^2)/2 = O_C(eta).

Boundary critical points have value zero. Thus S_T(C) is bounded by the fixed-radius count R_Q(r) for every fixed r>0 once T is large. The height-first theorem in fixed_radius therefore gives, for EVERY fixed C>0,

    limsup_T S_T(C)/N <= C0
       <= cot(1/sqrt(2))/(2sqrt(2))-1/4
       = 0.163749648160294... .                             (16)

With the mean_scale_transfer source inputs the sharper ceiling is

    limsup_T S_T(C)/N <= 0.1436296658.                       (17)

This use of the height-first result is valid for a ceiling, not a derivation of the new moving equivalence. No rate of r(T) is needed: first bound by each fixed r, then send r down to zero. Separately ordered_contacts bounds limsup e_T by 0.288128641847 with its stated inputs. None of these constants is zero. Inequalities (14)-(15) do not improve these numerical ceilings.

The exact remaining arithmetic condition is

    for every fixed C>0, S_T(C)/N -> 0,

or equivalently the moving ordered-pair condition (2). The local arguments establish detection and charge, not population disappearance. In particular RH plus the supplied moment inequalities has NOT here been shown to imply this condition. The square contact budget is used only for integrability, not promoted to a vanishing budget.

## 4. Adverse controls and why the width is sharp

For two equally weighted sites at +/-d/2 in scaled units, the sole nonzero upper critical point is

    z=i sqrt(1+d^2/4),
    h=sqrt(1+d^2/4)-1,
    h(2+h)=d^2/4,
    h/d^2 -> 1/8.

The off-self excess per label is r(d/eta).

* A gap d=M eta has positive limiting excess r(M) and a critical point at h/eta^2 -> M^2/8. Given one C, choose M^2>8C. The C-strip misses it. This refutes the single-C replacement, already for an exact finite two-site family.
* A gap d=sqrt(eta) has excess tending to zero but height h~eta/8. A strip of linear thickness eta counts it. The larger strip is not necessary for vanishing excess. A strip of thickness eta^4 misses d=eta even though its excess stays r(1)>0.
* A single site of order m has boundary critical order m-1. Excluding the lower boundary or counting distinct critical points loses ties.
* A rare tied cluster of m labels among N=m^2 labels has boundary critical order/N~1/m but ordered tie excess/N~1. It is consistent with a bounded cell-square sum of order N. Its contact-square average diverges like m. This can refute the FULL strip implication without integrability, not just its boundary restriction: put the cluster at 0 and the other N-m simple sites at successive positive integers, and set eta=m^-3. For h<=1/(10^6 m^2), localization gives |u-t_0|<=2sqrt(h)<1/(100m) at a nearest site. In H, the singular term m_0/(u-t_0) then has modulus at least 100m, while its same-site regular term and all other paired integer-site terms total at most 20m, using the convergent sum of inverse squares. Thus there are no positive-height critical points in this strip. For every fixed C, eventually S(C eta^2)=m-1=o(N), yet the overlap excess is at least 1-1/m. The occupancy-square sum is at most 2N, so its potential-square bound is still O(N). This is a finite-divisor control, not a zeta counterexample or a realization of all Montgomery data. It shows why deleting (12) is a real logical error.
* The scalar comparison in ordered_contacts with 1/4 label mass in doubles and the rest isolated obeys its two source budgets, including their whole refitted scalar family, while retaining positive ordered tie mass. Consequently those scalar budgets alone cannot force the moving count to be o(N). It is not a model of every joint arithmetic observable.

`check_moving_strip.py` checks the rational two-site numerator identity, the quadratic location and small-gap coefficient, exact rational overlap bounds, partner incidence versus edges and ordered pairs, the divergent contact-square control, and finite multisite Newton diagnostics using all paired terms. Changed controls must actually fail their intended assertions. Floating root finding is diagnostic only; the quadratic two-site identities and combinatorial controls use exact rational arithmetic.

The derivation uses the sibling fixed-radius, ramification, two-width, ordered-contact and mean-scale notes, with the peak-bridge endpoint normalization. The padded contact-square budget supplies the ordered-pair endpoint transfer. This is an ordinary conditional derivation, not independent analytic validation.
