# Isolation at every vanishing fraction of mean spacing

## Result and trust contract

This removes the superpolynomial restriction in `../cluster_transfer/README.md` for the two bounded population costs. Assume RH and the evaluated fixed-parameter moments and rational certificate of Xu, arXiv:2611.34546v3, Theorem 1 and Proposition 6.3, with the multiplier normalization established in `../joint_merger_cost/README.md`. These are source inputs, not independently reverified here. The additional continuous central mollifier bound is Young, arXiv:1002.4403v1, Lemma 3, with the fixed-support extension proved in Section 2 below. No new conjectural shifted-product mean is assumed.

Let L=log T, ell=log(T/(2pi)), and order all zero labels in (T,2T], counting multiplicity. For a>0 cut this finite list at each gap >=a/L. In particular zero gaps are not cut. Let m be a label's block size and N the label count. Define

    P_T(a) = N^(-1) sum_labels 1_{m>=2},
    C_T(a) = N^(-1) sum_labels (1-1/m)
           = N^(-1) sum_blocks (m-1).

Put p_H=0.7127406684, U=1-p_H=0.2872593316 and

    lambda = 88394823289/50000000000 > 2/3.

Then, conditional on precisely the source inputs just listed,

    lim_{a downarrow 0} limsup_{T -> infinity} P_T(a) <= U,
    lim_{a downarrow 0} limsup_{T -> infinity} C_T(a) <= U/2
                                                     =0.1436296658.       (1)

For every positive sequence a(T)->0, also

    limsup_T P_T(a(T)) <=0.2872593316,
    limsup_T C_T(a(T)) <=0.1436296658.                    (2)

The same statements hold on (0,X] with the single cutoff a/log X. The complement of P consists of simple labels with both available adjacent gaps at least the cutoff. Thus this is isolation among the actual zeta labels under RH, not merely simplicity of exact sites. There is no claim of a numerical fixed radius, no assertion that P tends to zero, and no pointwise branch-confinement theorem at this larger scale. However, `../fixed_radius/README.md` supplies the separate height-first geometric transfer. Its G_T(a)/N equals the adjacent-gap merger cost C_T(a), up to O(log T)/N for its shifted endpoints. Combining the two notes therefore gives

    lim_{r downarrow 0} limsup_{T -> infinity} R_Q(r)/N
        <= 0.1436296658.

This is an iterated-limit ceiling, not the assertion R_Q(r)/N<=C_T(a) for arbitrary fixed r,a.

Evidence grade: ordinary analytic argument from named published/preprint inputs, plus exact rational and finite numerical diagnostics. Not kernel checked, not independently refereed, and not an independent verification of Xu's moment or SDP computations.

## 1. What changes

A pointwise bound on zeta'' loses powers of height and cannot prove (1). We instead bound the squared mollified derivative on every label with a nearby partner:

    E_W[ B |F_P|^2 ] <<_{P,theta,W} a^2,  0<a<=1/2,    (3)

uniformly for sufficiently large T, where B=1_{m>=2}, F_P=zeta' B_P/ell, and W is any fixed nonnegative smooth square compactly supported in (1,2). All constants are for fixed strictly admissible parameters. The bad mask may depend arbitrarily on height and on a. It is not inserted into an arithmetic moment theorem.

A local Blaschke product gives one factor O(a) from the nearby partner. Its other factors decay geometrically in the number of labels in the cell. This cancels crowding before summing the cell suprema. Section 5 separately cuts long chains into bounded groups. Neither a maximum local occupancy bound nor a height-varying detector is used.

## 2. Continuous means for the exact Xu mollifier

Fix theta<1/2 and a real polynomial P with P(0)=0. Set U0=T/(2pi), M0=U0^theta and

    M(s)=sum_{n<=M0} mu(n) P(log(M0/n)/log M0) n^(-s),
    Y(s)=zeta(s) M(s).

This is exactly Xu's B_P. Young's psi(sigma0+it) is M(1/2+it): his coefficient shift cancels sigma0, and his Lemma 3 shifts zeta only. We first use that lemma at alpha=beta=0. It yields, for every fixed compactly supported smooth nonnegative V on a positive constant-factor height interval,

    integral V(t/T)|Y(1/2+it)|^2 dt << T.               (4)

Here are the support and normalization details, rather than an assumption of uniformity in a moving taper or exponent. Use Young's parameter U0, so his M=U0^theta is exact and theta and P are fixed. The weight V(t/T) is supported in [c U0,d U0] for fixed 0<c<d, for example inside [2pi U0,4pi U0]. Young states [U0/4,2U0]. His proof extends to [c U0,d U0] with constants depending on c,d,V:

* In Lemmas 4 and 5, Stirling and the approximate functional equation require t comparable to U0, not those numerical endpoints. Integration by parts in lines 231-251 has the same bounds since all weight derivatives are O_j(U0^(-j)), stronger than the required (U0/log U0)^(-j). The inequality |log(hm/kn)|>=1/(2 sqrt(hkmn)) is unchanged. For mn<=U0^(1+epsilon), the oscillatory denominator has a power saving since theta<1/2; the complementary range is suppressed to any power by the approximate-functional-equation weight. Summing h,k<=U0^theta retains an arbitrarily large saving by increasing the number of integrations.
* In the diagonal contour shift, lines 340-347 use M^2/t << U0^(2theta-1). Replacing the printed t>=U0/2 by t>=c U0 changes only a constant. The diagonal Mellin sums, Lemmas 6 and 7, are unchanged.
* On this support (t/(2pi))^(-alpha-beta)=U0^(-alpha-beta)(1+O(1/log U0)) for fixed small shifts, since log(t/U0)=O(1). This is exactly the replacement used in line 269. The removable alpha+beta=0 case is obtained by the same holomorphy argument, lines 304-309. In particular the central main coefficient is P(1)^2+theta^(-1) integral_0^1 P'(u)^2 du, so is bounded. Young normalizes P(1)=1; homogeneity treats P(1) nonzero. If P(1)=0, write P=(P+u)-u and use the square triangle inequality on two normalized polynomials. Zero P is trivial.

This proves the modest fixed-support version of (4) by the actual proof, without a uniform-in-exponent input. No attempt is made to obtain a mean for zeta(s)M(s) off the line by applying Young's shifts to M.

## 3. Bounded log-scaled shifts from the central mean alone

For each fixed R and each compact height core I strictly inside (T,2T), (4) implies

    sup_{|u|<=R} integral_I |Y(1/2+u/L+it)|^2 dt <<_R T.       (5)

For completeness the localization and interpolation are explicit. Choose fixed proportional intervals I inside I1 inside J inside (T,2T), with positive proportional margins, and a smooth V>=1 on J. Put

    A(s)=(sqrt(pi) L)^(-1) integral_{v in I1}
                     exp((s-1/2-iv)^2/L^2) dv,
    B0(s)=(s-1)/(s+1), G(s)=A(s) B0(s) Y(s).

G is holomorphic on -1/2<=Re(s)<=3/2, with the pole of zeta removed. On this strip A decays as exp(-dist(t,I1)^2/(2L^2)), up to a constant. On the core I, A=1+O(exp(-cT^2/L^2)) uniformly in the horizontal coordinate, and |B0| is bounded below. Also |B0|<=3 on the strip. Gaussian tails outside J beat all polynomial growth in height and T.

The central full-line squared norm of G is O(T), by (4). On Re(s)=3/2, both zeta and M are bounded by absolutely convergent series, uniformly in the cutoff, giving squared norm O(T). On Re(s)=-1/2, the functional equation gives |zeta|<<1+|t| and direct summation gives |M|<<M0^(3/2). Thus the full-line squared norm is O(T^(3+3theta)); Gaussian tails justify the same bound away from comparable heights. Vertical L2 three-lines on the two strips gives, at horizontal displacement x from 1/2,

    ||G(1/2+x+i .)||_2^2 << T                    (0<=x<=1),
    ||G(1/2+x+i .)||_2^2 << T^(1+(2+3theta)|x|) (-1<=x<=0).

One rigorous scalarization is to pair G(1/2+z+it) with an arbitrary fixed compactly supported L2 unit function of t, apply scalar three-lines, then take the supremum. The dual test is fixed while translating z. Gaussian localization makes these analytic functions bounded on the closed strips. At |x|<=R/L the last power is <=T exp((2+3theta)R). Remove A B0 on I to prove (5). This deliberately loose polynomial far-edge estimate suffices; no optimal depth exponent is needed.

## 4. Blaschke crowding cancellation and sampled derivative energy

Partition heights into cells of length 1/L with centers t_j. Only cells meeting supp W are needed. For large T their 5/L enlargements lie in a fixed core as in (5). Define

    S_j = sup_{|s-(1/2+it_j)|<=4/L} |Y(s)|.

The area submean inequality on disks of radius 1/L about points of the smaller disk gives

    S_j^2 <= C L^2 integral_{|s-(1/2+it_j)|<=5/L} |Y(s)|^2 dA(s).

The enlarged height intervals overlap at most a fixed number of times. Integrating (5) over a horizontal width 10/L therefore proves

    sum_j S_j^2 << T L.                                  (6)

At every zeta zero, Y'(rho)=zeta'(rho)M(rho), since the product-rule term zeta(rho)M'(rho) is zero. Thus F_P=Y'/ell on precisely the sampled labels; no derivative of a variable taper is discarded.

Let n_j be the number of zero labels in cell j, including repeats. Write z=L(s-1/2-it_j). For any bad label z_i in that cell, |z_i|<=1/2 and it has another label at distance <a<=1/2. That partner has modulus <=1. Factor Y, on the radius-4 disk, by the disk Blaschke factors for every zeta label in the cell and, if necessary, the external partner:

    b_alpha(z)=4(z-alpha)/(16-conj(alpha) z).

The quotient is holomorphic and bounded by S_j by maximum modulus, since each factor has modulus one on the boundary. Zeros of the mollifier cause no difficulty. For a repeated zero Y_z'(z_i)=0 exactly. Otherwise differentiate the one factor vanishing at z_i. Its derivative has modulus 4/(16-|z_i|^2)<=16/63<1. The partner factor has modulus at most (8/31)a<a. Every other selected factor has modulus at most 12/31<q=1/2, because |alpha|<=1 and |z_i|<=1/2. Consequently

    |Y_z'(z_i)| <= S_j a q^(max(n_j-2,0)).

If the partner is external there is an extra factor, so this weaker displayed bound remains valid. The elementary uniform bound

    n q^(2 max(n-2,0)) <=2, n>=1,

now yields

    sum_{bad labels in cell j}|F_P|^2
        <=2 (L/ell)^2 a^2 S_j^2.

Multiply by bounded W, sum (6), and divide by N_W asymptotic to a positive constant times TL to obtain (3). This proof keeps every bad label, including labels in arbitrarily crowded cells and arbitrary long chains. No bound on n_j is assumed. The argument also covers exact ties, on which the derivative is zero.

### Local neighbor counts, without a bound on their size

For label i let k_i be the number of OTHER labels in the chosen dyadic list with |gamma_h-gamma_i|<a/L, counting multiplicity. Then B_i=1_{k_i>=1} is the same bad mask. The argument also proves the stronger estimate

    E_W[B k_i |F_P|^2] << a^2.                         (6a)

To see this, select the union of all cell labels and all k_i neighbors in the radius-4 Blaschke factorization. All neighbors have scaled modulus at most 1. After the derivative factor and one partner factor are removed, at least max((n_j-2)_+,k_i-1) factors remain, each bounded by q=1/2. For simple labels this gives

    k_i |Y_z'(z_i)|^2
      <= a^2 S_j^2 k_i q^[2 max((n_j-2)_+,k_i-1)].

Use 2 max(u,v)>=u+v, k q^(k-1)<=1 for k>=1, and n q^((n-2)_+)<=2. Summing over the n_j labels bounds the cell energy by 2a^2 S_j^2, exactly as before. Repeated labels have zero derivative. Thus even a k_i-weighted energy has no hidden maximum-occupancy or maximum-k_i hypothesis. This is a linear neighbor weight, not a claim about arbitrary powers of k_i or whole-block size weights.

## 5. Bounded groups without losing bad labels

Fix an even integer K>=4. Leave blocks of size 1 through K unchanged. For each larger block of size m, put q0=ceil(m/K), and divide it consecutively into q0 groups with sizes floor(m/q0) or ceil(m/q0), distributing the remainder. Every such group has size between K/2 and K. All original nonsingleton labels are still in nonsingleton groups. There are no singleton remainders, and the bad mask B is unchanged. Denote the group size at a label by r, and put

    C_K,W=E_W B(1-1/r).

The original and grouped costs satisfy pointwise, hence for any weight,

    0 <= C_W-C_K,W <=2/K.                               (7)

For short original blocks the difference is zero; for long blocks it is 1/r-1/m<=2/K. This avoids silently comparing weighted numbers of cut edges along a possibly very long chain.

Every group has diameter <Ka/L. For Xu's nonnegative kernel D at a label in that group, K_psi(0)=1 and smooth evenness give

    D >= r(1-c (Ka)^2)                                  (8)

for sufficiently small a at fixed K and fixed kernel. The source's ell-scaled argument is kept exactly; ell/L is bounded and tends to one. Other labels only add nonnegative terms. This applies to Section 6.6's own kernel. At all labels D>=1, including singleton groups. Combining with Xu Lemma 3.1 gives

    Re q <=1-r/2+O(K^3 a^2)+O(1/ell) on B,
    Re q <=1/2+O(1/ell) everywhere.                      (9)

No growing K is put into a source moment estimate.

## 6. Transfer through the full lifted Gram certificate

Fix admissible exponents, finitely many detectors, the compressed coordinate vector w of Section 6.6, and the rational dual data. Work throughout with the same blocks and W. Their full unmasked moments are the original Xu moments. In particular E_W|w_i|^2=O(1) and the detector Gram is positive definite with bounded inverse, after fixing a finite positive-definite detector family.

Set S=1-B, Ymat=Re E_W[S w w*]. Constraints (i) and (iv) in Proposition 6.3 hold exactly for this indicator, regardless of its dependence on height. The only change in (ii) is that F is no longer SF. For any fixed detector combination H and fixed coordinate combination X,

    |E_W[B H conjugate(X)]|
       <=sqrt(E_W B|H|^2) sqrt(E_W |X|^2)=O(a).          (10)

This uses (3) and the full second moments, including the lifted product and q coordinates. There is no fourth moment of the long witness and no boundedness assertion for w on each bad label. In the least-squares inequality use the full finite-height coefficients D^(-1)m, which stay bounded. Expanding E_W S|X-beta^T F|^2>=0, replacing the cross moment by the full one with (10), and bounding E_W S|beta^T F|^2 by the full quadratic norm proves

    Ymat_sel >= M_sel-O(a) I.                           (11)

The implied constants are fixed-dimensional and mask independent. Equivalently, the missing detector norm is O(a^2) and the mixed term costs O(a). These estimates also handle all real detector combinations and the fixed compression.

From (9), with p=E_W S,

    Ymat_0q >= E_W Re q + E_W B(r-2)/2
                          -O(K^3a^2)-O(1/ell),
    Ymat_0q <= p/2+O(1/ell).                            (12)

Pair (11)-(12) with the actual fixed rational dual. All PSD/reshuffle terms retain their sign. The residual coefficient error is bounded exactly as in Xu (6.4), because 0<=Ymat<=O_w still holds. In particular the lower-sign multiplier is lambda, not twice lambda. For every epsilon>0 one can first fix admissible parameters and a finite detector approximation so that their baseline is >=p_H-epsilon and their lower-sign multiplier is lambda (or tends to it and remains >2/3). Thus there is a constant A_epsilon, independent of K,a,T, apart from the displayed fixed-kernel constants, such that

    E_W B[1+lambda(r-2)/2]
       <= U+epsilon+A_epsilon(a+K^3a^2)+o_T(1).         (13)

A change to any fixed nearby multiplier >2/3 does not change the following comparison. The exact all-integer identity

    [1+lambda(r-2)/2]/2-(1-1/r)
       =(r-2)[lambda/4-1/(2r)] >=0, r>=2,              (14)

gives simultaneously

    P_W <= U+epsilon+A_epsilon(a+K^3a^2)+o_T(1),
    C_W <= (U+epsilon)/2+2/K
                   +(A_epsilon/2)(a+K^3a^2)+o_T(1).  (15)

For P alone, (9) can instead use the actual partner, giving D>=2-O(a^2) on B, and dispense with K. Equation (15) is sufficient for both conclusions. Constants may depend on the fixed smooth weight, kernel, detector and exponents; no endpoint uniformity is asserted. Taking T first, then a down to zero, then K to infinity and epsilon down to zero proves the weighted form of (1). These successive choices do not require any rate relating a and T.

### Direct local-neighbor charge in the same dual

The i-specific k_i above can also replace the bounded group count in the sign constraint, without substituting k_i for r in the merger-cost identity (14). For a fixed smooth nonnegative kernel, uniformly for small a and all sufficiently large T,

    D_i >= 1+(1-c a^2)k_i.

Keeping this multiplicative loss, rather than calling it an additive O(a^2) uniformly in unbounded k_i, gives

    Ymat_0q >= E_W Re q
        + (1/2) E_W B[(1-c a^2)k_i-1] - O(1/ell).

The original unweighted bad-detector estimate (3) already suffices for every projection pairing in (10). No k_i-weighted w-moment is required. Pairing with the same dual therefore yields

    E_W B[1+(lambda/2)((1-c a^2)k_i-1)]
        <= U+epsilon+O_epsilon(a)+o_T(1).             (13a)

In particular the unbounded k_i does not obstruct the transfer. With the actual fixed lambda given above, 0<lambda<2, the left side is a sum of nonnegative multiples of E_W B and E_W B k_i for sufficiently small a. Thus it bounds E_W B k_i before removing the factor 1-c a^2. The same holds for nearby admissible multipliers. This is a smooth-weight neighbor budget, not an automatic sharp-window unweighting of an unbounded cost: Section 7's bounded-tail argument is only for P and C. Estimate (6a) supplies a stronger energy fact if needed, but is not a substitute for a weighted full-moment theorem for w.

## 7. Sharp dyads, first segments and every vanishing sequence

For the sharp dyad, build the blocks on its full finite label list before selecting W. Choose a smooth square 0<=W<=1 supported compactly inside (1,2), with integral_1^2(1-W)<=delta. The proof above permits exactly this mask, including its endpoint-cut blocks. Since both target per-label costs are in [0,1],

    sum_sharp cost <= sum W cost + (N-N_W).

Riemann-von Mangoldt makes (N-N_W)/N<=delta+o(1). Use (15) for fixed delta, then the limits in its stated order, then delta down to zero. This removes weights without a height-varying Young taper or a uniform arithmetic endpoint estimate. The bounded cost argument is not used to claim an untruncated quadratic block moment.

Both P_T(a) and C_T(a) are nondecreasing in a: increasing the threshold only joins blocks. Consequently for any sequence a(T)->0 and each fixed a>0, eventually P_T(a(T))<=P_T(a) and C_T(a(T))<=C_T(a). This proves (2) directly from (1), including sequences with arbitrarily slow convergence.

For (0,X], retain the finitely many dyads above X/2^J and use the same cutoff a/log X on each. In a retained dyad with lower endpoint T_j, its local mean-scale parameter is a log T_j/log X<=a. Apply the dyadic bound by monotonicity and then take X to infinity. Cutting a block at one dyadic boundary changes the total unweighted merger cost by at most one. For P it changes at most two labels (a nonsingleton side can become singleton only when it has one label). Ties on a height boundary can consistently be assigned to one side; the usual O(log X) endpoint label bound also suffices. The omitted tail costs at most N(X/2^J). Take X first, a down to zero, then J to infinity. The same monotonicity proves all vanishing sequences for first segments as well.

## 8. Sources and executed diagnostics

Sources:

* `young-1002.4403v1.txt`, Lemma 3 lines 95-109, support conditions 71-82, Lemma 5 and integration by parts 201-251, diagonal 254-347, central continuation 304-309.
* `xu-2611.34546v3.txt`, mollifier 338-354, Proposition 6.3 and dual 1291-1329, endpoint data 1349-1372. The companion archive is read as data only.
* `../joint_merger_cost/README.md`, exact multiplier and its scalar normalization, and the proof of (14).

Run from the repository root:

    python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/mean_scale_transfer/check_mean_scale.py

`stdout.json` is actual captured stdout, byte-compared with a fresh replay. `execution.json` records an additional replay under an enforced 600 MiB address-space cap and one-core CPU affinity: exit 0, maximum RSS 17,892 KiB. The initial optional the optional external timing utility probe was unavailable; the successful resource record uses stdlib `resource.getrusage`. The stdlib script verifies exact Blaschke rational bounds, eight exact finite Blaschke-product derivative energies, the crowding maximum and its infinite-tail ratio, 12,000 balanced long-chain partition cases, weighted cost loss, 9,999 integer multiplier comparisons and the exact decimals, a near-double-root derivative example, and four adverse controls. The numerical example is an analytic polynomial diagnostic, not numerical zeta data. The controls demonstrate why deleting geometric crowding, leaving singleton remainders, or lowering the sign multiplier invalidates the corresponding proof step. These checks do not certify the asymptotic arithmetic inputs or constitute independent analytic review.

The finite checker carries historical source-data digests as identifiers. It does not open source files or require a local landing directory. Those digests are not a fresh verification of the cited analytic inputs.
