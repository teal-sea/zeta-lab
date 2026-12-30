# Ordered contacts and the actual two-width excess

## Outcome and trust contract

Assume RH, the fixed-parameter Xu moment identities and evaluated Section 6 rational dual used in `../mean_scale_transfer/README.md`, and its continuous mollifier estimate (3). These inputs have not been independently reverified here. The argument below transfers them to each label's OWN neighbor count, including unbounded counts, and to the actual finite-prime two-width energy.

For I=(T,2T], L=log T, N=#I counting labels, define

    k_i(a)=#{j in I: j!=i, |gamma_i-gamma_j|<a/L},
    B_i=1_{k_i>=1}, J_T(a)=N^(-1) sum_i k_i(a),
    J0=lim_{a downarrow0} limsup_T J_T(a).

Ties count as different labels. This is not the adjacent-gap atom C0 and not the block merger cost. The result is

    J0 <= R = 0.28812864184655439393834594780466374...
            < 0.288128641847.                                  (A)

The exact rational R is printed in `stdout.txt`. With EXACTLY Theta_U and the width schedule of `../two_widths/README.md`, equation (1), this gives

    limsup_T (Theta_U-N)/N <= R.                                (B)

This is a constant saving, not little-o. It improves the explicit classical ordered-pair comparator 2 times the fixed-radius bound, approximately 0.327499296320589. No literature priority, record, external review, or validation of upstream computations is claimed. Evidence: ordinary analytic derivation conditional on the specified source inputs, plus an own exact rational implementation anchored to Xu's p0 and t0. No proof-kernel check or independent analytic referee was run.

## 1. Simultaneous budgets on actual contacts

Write U=0.2872593316, lambda=88394823289/50000000000, and

    h(k)=1+lambda(k-1)/2, c_t(k)=[1+t(k-1)/2]^2, k>=1.

For every fixed t>=0 and its fixed refitted detector F_t, the transferred sharp-dyad inequalities are, in the limiting sense described below,

    E B h(k) <= U,       E B c_t(k) <= V(t).                    (C)

E B means N^(-1) sum over bad labels, NOT conditional expectation divided by the bad population. Both inequalities hold on the same labels and counts. We never replace k by a chain's mass. A three-label chain can have counts 1,2,1. A tied triple has counts 2,2,2.

Here is the unbounded-count transfer. For either fixed source kernel, positivity and even smoothness at the origin give at EVERY label

    D_i >= 1+(1-C a^2) k_i.

The constant does not depend on k_i or T. Xu Lemma 3.1 therefore gives

    Re q_i <= (1-k_i)/2+C a^2 k_i+O(1/log T).

Use S=1-B in the full Section 6 lifted Gram argument of mean_scale_transfer, Section 6. Its detector error is O(a) by (3), independently of the mask. The lower-sign constraint now retains (k-1)/2 rather than (r-2)/2. Pairing with the SAME rational dual yields

    E_W B h(k) <= U+epsilon+O_epsilon(a)
                       +O_epsilon(a^2 E_W B k)+o_T(1).         (D)

No growing multiplicity is hidden in the additive error. The last term can be absorbed for sufficiently small a, since h(k)>=c k with c>0. Alternatively the next square bound supplies a bounded first moment.

For the second budget put A_i=1+t(k_i-1)/2 on B and rho=1-F_t-tq. For fixed positive t, k<=C_t A, so the pointwise inequality is

    Re(1-tq) >= (1-C_t a^2-O_t(1/log T)) A  on B.

The real part on the right is positive for small a and large T. The L2 triangle inequality, with all norms using the same weighted zero measure, gives

    (1-C_t a^2-O_t(1/log T)) ||B A||_2
        <= ||B(1-tq)||_2
        <= ||rho||_2+||B F_t||_2
        <= sqrt(V_admissible(t)+o_T(1))+O_t(a).                 (E)

For t=0 use the corresponding constant bracket directly. This proves the full square budget without assuming a uniform additive o(1) INSIDE its square, and without a fourth moment. It permits k growing with T. In particular for fixed positive t it bounds E B k^2 uniformly as a goes to zero. Consequently E B k 1_{k>K} <= C/K. This is a legitimate uniform integrability bound for the objective, but not a claim of uniform integrability of k^2.

For each epsilon, freeze admissible parameters, detector coefficients and the finite Section 6 approximation FIRST. Take T to infinity, then a down to zero, then improve fixed parameters to the source endpoints and send epsilon to zero. Every scalar dual below can be applied directly before the limits, so no square retention under weak convergence is required.

## 2. Sharp endpoints without deleting high-cost labels

Define k and B from the exact list I throughout. Set B=0 outside I in any surrounding tap. Cover [1,2] by finitely many intervals (c_j,2c_j), inside (1-eta,2+eta), and choose smooth square weights W_j supported in those intervals whose sum is one on [1,2] and is at most one outside. Such a cover follows by normalizing the squares of a finite bump cover and multiplying by a smooth plateau. Use the tap height c_j T for the jth source moment theorem. The neighbor cutoff is the COMMON physical cutoff a/log T for all taps. Its local scaled parameter is a log(c_j T)/log T, bounded by 2a for large T. Each tap's mollifier and source exponents are fixed relative to that tap; no height-varying polynomial is inserted into a source theorem.

The bad norm estimate applies even when the partner lies outside supp W_j: the smooth support has a fixed proportional collar, whereas partner distance is at most a/log T. The mask may restrict arbitrarily to I. All sign estimates use full zero sums D, which only dominate more than the neighbors retained in I. Thus the same two weighted estimates hold with B=0 outside I. Sum the nonnegative costs over this cover. The left sides are EXACTLY the sharp sums on I. Riemann-von Mangoldt makes the sum of tap normalizations at most (1+O(eta)+o_T(1))N. Remove eta only after the height and cutoff limits, and after fixing each finite cover. Nothing is discarded by a label-count bound, and neither endpoints nor quadratic costs need a missing tail estimate.

## 3. Exact refitting of the Section 4 witness

We recompute the Section 4 endpoint Gram from its formulas, not by executing the supplied archive. For the source g_star of (4.3), k=g_star*g_star, q=J+a0, let A be detector means, V their covariance, C their covariance with J, h=E q, and vj=Var J. With the uncentred detector Gram G=V+AA^T and z=C+A h, least squares at FIXED t gives

    coefficients(F_t)=G^(-1) A-t G^(-1) z,
    V(t)=1-A^T G^(-1) A-2bt+delta t^2,
    b=h-z^T G^(-1) A,
    delta=vj+h^2-z^T G^(-1) z>0.

The exact calculation returns

    1-A^T G^(-1) A = 8/27,
    delta = 4826245010227457178772530978845119244788120650314257
            /719565938065032268342099968000000000000000000000000000,
    b/delta=t0,
    V(t)=1-p0+delta(t-t0)^2.                                (F)

p0 and t0 agree EXACTLY with the source constants pinned in joint_merger_cost. The code uses Legendre integral profiles b_0 through b_19. It checks A_j=C_j=0 for j=20,21; the analytic reason all higher entries vanish is that the derivative representer for C is a polynomial of degree at most 19, while the mean representer has degree one. Orthogonality gives V diagonal except its (0,0) correction, and thus the full taper optimum is attained in this finite space. The finite calculation alone is not used to infer the infinite vanishing claim.

This explicitly pays the refit variance. Using V(t0) unchanged after moving t would be false. The endpoint coefficients are approached by fixed admissible exponents before taking their endpoint limit, as in Xu Section 4.5. They are never evaluated as a height-varying endpoint detector.

## 4. Sharp integer optimization, then a stronger refit

We solve max sum_{k>=1} k x_k under sum h(k)x_k<=U, sum c_t(k)x_k<=V(t), x_k>=0. The optional population constraint sum x_k<=1 is slack at all the witnesses below.

At the original t=t0, the optimum is supported at k=2,3. Set h_j=h(j), c_j=c_t0(j), d=h_2 c_3-h_3 c_2. Then

    x_2=(U c_3-V(t0) h_3)/d,
    x_3=(V(t0) h_2-U c_2)/d,
    alpha=(2c_3-3c_2)/d, beta=(3h_2-2h_3)/d.

All four quantities are strictly positive. For EVERY integer k>=1,

    alpha h(k)+beta c_t0(k)-k
        = beta t0^2 (k-2)(k-3)/4 >=0.                        (G)

This proves the all-integer dual, including the infinite tail. The x_2,x_3 witness attains both budgets and the dual value. The exact optimum is

    0.30649340831749381123263536523371392... .

Thus BOTH fixed budgets beat the stated classical comparator. They do not give zero.

The suggested t=2(sqrt(2)-1) has c_t(k)>=k for every integer k>=1, equality at k=1,2. A rational just above it, bracketed by exact squaring in the code, yields the valid bound 0.2926892771783847095... after paying (F). Keeping the first budget then permits a further improvement. Choose the routine rational t=9/5. Its actual residual cost is

    V(9/5)=0.30018868653011332092603665652832011...,

which is NOT the old optimal cost. At this t, c_2=361/100 and

    alpha=161000000000/172605176711,
    beta=11605176711/172605176711.

Both multipliers are positive and

    alpha h(k)+beta c_9/5(k)-k
       = beta (9/5)^2 (k-1)(k-2)/4 >=0                       (H)

for every integer k>=1. Therefore R=alpha U+beta V(9/5) is precisely (A). The sharp primal witness at these prices is

    x_2=(V(9/5)-U)/(361/100-h_2), x_1=U-h_2 x_2.

Both are positive, their sum is below one, and both budgets are attained. These are label fractions. They can be approximated by rational populations of tied pairs and triples with the rest singleton, so the neighbor-count interpretation itself does not invalidate the scalar witness. This is not an assertion that such a divisor satisfies the full arithmetic moment data. We do not claim t=9/5 is the global best real refit. It was chosen from a small scout, then frozen and proved by exact arithmetic.

## 5. Transfer to the real two-width energy

Let w=2pi/L^2, Delta=2pi/L and r be the overlap in two_widths. Rewrite its equation (1) with LABELS, subtracting just the N self-labels. It becomes

    (Theta_U-N)/N
      = N^(-1) sum_{i!=j, |gamma_i-gamma_j|<Delta}
                      r((gamma_i-gamma_j)/w)+O(L^(-3)).       (I)

The off-self ties in D-N are included here with r(0)=1. This is an identity for the actual finite-prime quantity given that note's input, not a surrogate cluster statistic.

We need an ACTUAL restricted pair bound to remove the noncollapsing annulus. Take the positive Fejer test of bandwidth 1/4 in normalized lag u=(gamma_i-gamma_j)L/(2pi). It has a positive minimum on |u|<=1. The restricted Montgomery formula on this sharp dyad, established in fixed_radius Section 6, bounds its full pair sum by C N. The usual physical weight is 1+o(1) throughout this compact mean-scale range. Positivity therefore gives

    #{(i,j): |gamma_i-gamma_j|<Delta} <= C' N.                (J)

This includes ties and arbitrary occupancies. It is not the crude O(NL) unit-count bound. For fixed epsilon>0, the annulus epsilon/L<=|gap|<Delta has r(gap/w)<=C_epsilon L^(-4), from the exact overlap rational function. Equations (I)-(J), together with 0<=r<=1, yield

    (Theta_U-N)/N <= J_T(epsilon)+O_epsilon(L^(-4))+O(L^(-3)).

Take T first, then epsilon down to zero to obtain (B). This kills the noncollapsing tails with the actual restricted pair arithmetic. It does not confuse decay as a tail cutoff grows with vanishing on a fixed mean-scale annulus.

## 6. What blocks little-o and what further prices would need

Already x_1=1/4, all other x_k=0, obeys h_1=c_t(1)=1 and both scalar budgets for EVERY t, since min_t V(t)=1-p0>1/4 and U>1/4. It has positive ordered atom 1/4. Thus even the entire refitted one-parameter family of scalar budgets cannot force J0=0. This witness has k=1, not block size one: it represents labels in doubles.

The sharp witnesses for the fixed and retuned optimizations also show exactly where their scalar inequalities lose strictness. Further nonnegative terms can be retained: D-(1+k) in the sign constraint and the corresponding extra positive real-part credit in the residual, and the unused residual norm on S. But there is no proved positive population lower bound for these terms here. A new bound on such a common-population slack, or additional joint Gram constraints excluding the equality face, could give more. Merely naming the terms or deleting a square cannot. The stronger Section 6 kernel is not Section 7's kernel, so a packing payment for one cannot be copied to the other.

In (I), the noncollapsing annular tail is removed and the remaining energy is bounded ABOVE by the height-first ordered-contact atom J0. This is not an equivalence: at the fixed width w=2pi/L^2, gaps of size 1/(L sqrt(log L)) collapse on the mean-spacing scale but have gap/w tending to infinity and hence overlap tending to zero. Thus Theta_U=N+o(N) at this particular width need not force J0=0; neither the finite-prime truncation nor the nonnegative overlap converts our constant bound into little-o. See [the synthesis](../MERGER_DENSITY.md) for the exact normalized energy bound and the distinctions between repeats, adjacent contacts and ordered contacts.

## 7. Execution, limits, and sources

Run from the repository root:

    python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/ordered_contacts/check_contacts.py

Stdlib only, under one-core affinity and a 600 MiB address-space cap. Actual raw stdout including the resource line is `stdout.txt`: exit 0, maximum RSS 13,624 KiB in the recorded run. The first run failed on a proposed nonnegative witness whose tiny k=1 mass was actually negative at the rational-above-radical parameter. That witness was removed, not silently accepted. The final stronger t=9/5 witness is checked exactly. Two subsequent clean executions passed; execution is not independent analytic verification.

The script recomputes g_star convolution, its normalization and moments, exact p0/t0 anchors, affine refit versus direct uncentred Gram expansion, 10,000 integers in each of three inequality families, feasible attaining populations, and four changed controls. Infinite integer coverage comes from (G)-(H), not enumeration. Its changed controls reject suppressing the refit cost, confusing own neighbors with total mass, reversing a dual price, and a wrong factor in the finite occupancy Cauchy control. No high-height zeta samples are generated. No ancillary code, installation, external compute, spend, push, or upstream edit occurred.

Source: `xu-2611.34546v3.txt`, Sections 2.2, 3.1, 4.2-4.6 and 6.3-6.6. Source archive `anc/second_order/local_certificate.py` was read as text for conventions only, never imported or executed. The supplied PDF and archive remain data. The directory is the only write scope.
