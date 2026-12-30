# Robust multiplicity tests for positive tiny gaps

Status: ordinary analytic transfer proved below, conditional on RH, the unit-count input (5) of ../peak_branch_bridge/README.md, and the evaluated moment and certificate identities of Xu, arXiv:2611.34546v3. This is not an independent verification of Xu's moment calculations or rational dual certificate. No new unconditional simplicity claim is made.

## 1. Objects and conclusion

Use the bridge's Q, N, E and regular r <= exp(-(log T)^3), with its stated height restrictions and eta=2. Put L=log T and

    d_T = 4 sqrt(2) pi/L exp(-L^2/(12A)).

Split the ordered zero labels, including repetitions, at every positive gap >= d_T. A block has m labels. Write S for the labels in singleton blocks and B=1-S. For each label let m denote its block size, not the multiplicity of its individual site. Set

    P_T = (1/N) sum B,
    C_T = (1/N) sum B (m-1)/m = (1/N) sum_blocks (m-1).

The bridge gives E/N <= R_Q(r)/N <= C_T. The following limits hold also for sharp dyads and for initial-segment blocks cut at d_X, with N replaced by the corresponding total label count:

    limsup P_T <= 1-p1 <= 0.2872593316,
    limsup C_T <= (1-p0)/2 = 0.14631769695623...,
    limsup R_Q(r)/N <= (1-p0)/2.

Here p1 can be the safely truncated Theorem 1 value 0.7127406684. The exact second-order value is Xu (4.4):

    p0 = 3413914900541438580624509235808381477124808899103359
         /4826245010227457178772530978845119244788120650314257.

The R bound is uniform over all regular radii in the stated interval. For an initial segment, the corresponding claim is about the block merger budget, or the sum of confined branching counts on a dyadic decomposition. It does not assert an unproved global Xi proper-map identity.

More useful simultaneous constraints, before optimizing them, are given in Sections 4 and 5. They distinguish block sizes, so positive tiny gaps are charged exactly like ties at the scale of these tests.

## 2. Noncircular diameter bound

For sufficiently large T, 6AL d_T < 1. If a block contained more than 6AL labels, take the first floor(6AL)+1 labels. Their span is at most floor(6AL)d_T < 1, so all are within distance 1 of the first label, contradicting (6) of the bridge, which follows solely from (5). This applies to zero gaps too. Hence every block has

    m <= 6AL,    diam(block) <= 6AL d_T
       = 24 sqrt(2) pi A exp(-L^2/(12A)).                 (A)

There is no assumed diameter bound in this argument. In particular T^D diam(block) -> 0 for each fixed D. The proof works in any fixed constant-factor enlargement of the height window, with a changed constant. It also works for a cutoff bounded by C exp(-c(log T)^2), for fixed C,c>0. These uniform versions are used in removing masks below.

## 3. Pointwise analytic transfer, including all error multipliers

Fix strictly admissible theta<1/2, psi<1, a kernel g, finitely many polynomial tapers and fixed real detector coefficients. Xu's logarithm is ell=log(T/(2pi)), whereas the bridge uses L=log T. Keep ell in the polynomials and the explicit formula; ell/L -> 1. Nothing requires changing a source formula from one normalization to the other.

Let zeta derivatives be taken in the complex s variable. On a fixed strip about Re(s)=1/2 and heights in a constant-factor dyad, standard polynomial growth of zeta and Cauchy's estimate imply

    sup (|zeta'|+|zeta''|) <= C T^2.

For example use a fixed disk contained in Re(s)>0, the elementary continuation bound zeta(s)=O(T^(1-sigma)) there, and Cauchy on a smaller disk. The loose exponent 2 suffices. Each fixed taper mollifier satisfies |M(s)| <= C T^(theta/2) on the critical line. If a label has a second label at the same site, zeta'=0 exactly. Otherwise choose a different site in its block, at separation h <= diam(block). Taylor's integral remainder and zeta(s)=zeta(s+ih)=0 give

    |zeta'(s)| <= |h| sup|zeta''|/2.

Thus every nonsingleton label, whether or not its own zero is simple, satisfies for each detector F=zeta'M/ell

    |F| <= C T^3 diam(block) =: e_T,
    T^D e_T -> 0 for every fixed D.                    (B)

This is a derivative Taylor estimate, not an inference from the exact-tie conclusion.

Every fixed short letter H has bounded Dirichlet coefficients and length <=T^theta, so |H| <= C T^(theta/2). Its quadratic products have size <= C T^theta. Also |J| <= C T^(psi/2) times a fixed logarithmic power, from its defining prime-power sum. Consequently the entire finite vector w in Proposition 6.3, the residual, each fixed linear combination, each fourth-order short-polynomial expression, and every error product used below have a bound T^C for a fixed C. Multiplying any of these by e_T or e_T^2 is o(T^-D) for every fixed D, even after summing O(T log T) labels. Inverses of the finite detector Gram matrices are bounded for large T once their positive-definite limits are fixed. Fixed dual multipliers, matrix dimensions, taper coefficients and compression matrices are constants. No inverse of a shrinking cluster gap is introduced. One must first choose a finite positive-definite taper family; the all-taper closure is reached afterwards by the source's approximation argument.

For the explicit-formula test define the nonnegative quantity

    D_gamma = sum_all_labels K_psi((gamma'-gamma)ell/(2pi)).

Xu Lemma 3.1 evaluates it. Evenness and smoothness of K_psi at zero, K_psi(0)=1 and K_psi'(0)=0 imply, uniformly on one block,

    D_gamma >= m(1-C_g (ell diam(block))^2) = m-o(T^-D).

The last assertion uses m<=6AL. All other terms are nonnegative. Hence q=J+a obeys

    Re q <= 1-m/2 + eps_T,   eps_T=O(1/ell)+o(T^-D),   (C)

uniformly at every label. In particular Re q<=1/2+eps_T everywhere, and Re q<=eps_T on B. The source's evaluated identity (3.3) is the analytic input here. The robust inequality itself needs only its uniform O(1/ell) consequence, not its sharper displayed remainder.

## 4. Full second-order residual budget

Let t>=0 be fixed and F a fixed real combination of the mollified derivative detectors. At every label in a block of size m>=2, (B)-(C) give

    Re(1-F-tq) >= 1+t(m-2)/2 - u_T,
    u_T = t eps_T + O(e_T) = o(1).

For large T the right side is positive, uniformly for all 2<=m<=6AL. Therefore the full, unlinearized lower bound is

    |1-F-tq|^2 >= [1+t(m-2)/2-u_T]^2.                (D)

The o(1) inside the bracket is uniform in m. It is not legitimate to expand this as the same square minus an absolute o(1) uniformly over all m: its cross error is O(u_T m). Instead write a_m=1+t(m-2)/2>=1 and observe (a_m-u_T)^2 >= (1-u_T)^2 a_m^2. The source residual second moment is bounded, so

    E_W B a_m^2 <= E_W |1-F-tq|^2/(1-u_T)^2.

At fixed admissible exponents the right side tends to 1-kappa(theta,psi). This controls every multiplicity, including m growing with height. There is also the stronger D_gamma-based bracket [1+t(D_gamma-2)/2-O(e_T)-O(1/ell)]_+^2; no near-diagonal terms have been subtracted from the original norm.

For the certificate (4.4), take fixed coefficients tending to its endpoint coefficients, with endpoint t=tau_*=0.73879626316... . Take height limits before exponent limits. Every resulting subsequential block-label distribution x_m satisfies

    sum_(m>=2) x_m [1+t(m-2)/2]^2 <= 1-p0.          (E)

This is a constraint on label fractions x_m, not site fractions. In particular for every fixed M>=2,

    limsup fraction{labels with m>M}
       <= (1-p0)/[1+t(M-1)/2]^2.

This also passes to initial segments by the bounded-tail argument of Section 6. Consequently block-label distributions are tight and every subsequential distribution has sum_(m>=1) x_m=1; lost mass at m=infinity cannot evade the simultaneous budgets. For a finite-height statement use the actual admissible-exponent t and kappa and the uniform u_T correction above.

For t>=1/3 and integer m>=2,

    [1+t(m-2)/2]^2 >= 1+t(m-2) >= 2(m-1)/m.

The last inequality is equality at m=2 and follows from t>=1/m for m>=3. Thus (E) yields the merger bound in Section 1. Higher block sizes pay quadratically, a stronger constraint than merely linearizing Xu (7.1).

## 5. Robust Section 6 and its extra multiplicity dependence

Use Y=Re E_W[S ww*], with S the singleton-block mask, not the exact-simple-zero indicator. Constraints (i) and (iv) of Xu Proposition 6.3 hold exactly for any indicator mask. For (ii), write F=S F+BF. The extra cross terms in the least-squares proof are bounded by O(e_T T^C); Section 3 controls all factors. Alternatively evaluate the same bounded optimal coefficients D^(-1)m at finite height. In fixed dimension this proves

    Y_sel >= M_sel-o(1) I.

No new arithmetic moment evaluation is needed, since O_w and M_sel are still the original, unmasked full moments. Finally (C) gives the sharpened constraint

    E_W Re q + E_W[B(m-2)/2] - eps_T
       <= Y_0q <= E_W S/2 + eps_T.                 (F)

The lower inequality follows by subtracting E_W B Re q, so its sign is fixed. It retains all high-multiplicity payment. Let lambda>=0 denote the dual multiplier of the LOWER inequality in (iii), with exactly the normalization used by the source's dual pairing. The same rational dual certificate and the same residual-entry correction epsilon then give

    E_W S >= c-epsilon
               + lambda E_W[B(m-2)/2] - o(1).      (G)

All multiplier errors are controlled in Section 3. Even if the expectation in (F) grows, the inequality is not multiplied by an unbounded error: eps_T is additive and independent of m. With the source Theorem 1 endpoint evaluation this gives the simultaneous limiting constraint

    sum_(m>=2) x_m [1+lambda(m-2)/2] <= 1-p1.     (H)

The peer extracting the actual rational dual coefficient must supply lambda; this note deliberately does not invent its value. The coefficient is not automatically 2lambda from Lemma 6.2: that lemma uses a different, explicitly normalized identity. For that lemma itself the strengthened conclusion is

    p >= its original right side + lambda E_W[B(m-2)] - o(1),

as is seen directly from its -2lambda Re q term. Section 6 does not supply a scalar residual square with Theorem 1's constant. Equations (G)-(H), not an imaginary Theorem 1 square, are its justified stronger m-dependence. Dropping the nonnegative extra term already proves E_W S>=p1-o(1).

The endpoint all-detector closure is not a height-varying detector. For any requested tolerance first choose the finite polynomial approximation and fixed rational dual data, take T->infinity, then improve that approximation and take (theta,psi)->(1/2,1). Products of letters require 2theta<1; the source's longest detector pairing has d=8 and psi=2theta. The original witness separately requires psi<1. No uniformity at either endpoint is asserted.

## 6. Removing smooth weights and cross-height masks

Lemma 2.1 is stated for functions depending only on exact multiplicity. These masks do not. Here is a separate passage, which also handles the unbounded positive costs in (E) and (H).

First prove the weighted estimates above uniformly for the mask built at any cutoff <=C exp(-c(log T)^2), with fixed C,c. The proofs use only (A)-(C), so this uniformity is explicit; no arithmetic coefficients depend on the mask. Restricting or extending a block across a fixed endpoint changes only the block intersecting that endpoint. It contains O(log T) labels and has diameter o(1). For a quadratic-in-m label cost the total discrepancy is O((log T)^3)=o(T log T).

To pass to an unweighted dyad [T,2T], fix a small epsilon>0. Cover [1,2] by finitely many open intervals (a,2a). Choose a smooth nonnegative partition equal to 1 on [1,2], supported in (1-epsilon,2+epsilon), with sum <=1 outside [1,2]. Such a partition can be written as a finite sum of squares of smooth functions supported in the individual intervals: start with bump functions f_j whose squares sum positively on a neighborhood, multiply by a smooth plateau cutoff chi, and divide by sqrt(sum f_j^2). Each summand is an allowed W at height aT. Use the same cutoff d_T and extended block mask in every summand. In this fixed constant-factor range it obeys the uniform small-cutoff version of Sections 2-3, even when d_T is larger than d_(aT).

For each nonnegative cost, sum its weighted upper bounds and use positivity to drop contributions outside [T,2T]. Riemann-von Mangoldt gives sum N_W = (T log T/(2pi))(1+O(epsilon)+o(1)), since the partition's integral is 1+O(epsilon). Thus the identical bound holds on the sharp dyad after T->infinity, then epsilon->0. For the singleton lower bound apply this to the bad-label cost B. This is also a valid alternative to a trim argument. Trimming a quadratic multiplicity cost just by the number of deleted labels would be invalid.

For initial segments (0,X], define blocks using the single cutoff d_X and cut them at endpoints. Fix J. The dyads (X/2^(j+1),X/2^j], j<J, have cutoffs d_X bounded by C exp(-c(log T_j)^2). Their blocks can be tested directly with the uniform cutoff version above; alternatively they refine the larger local-cutoff blocks, and all costs used here are nondecreasing in block size. At each of the finitely many cuts the discrepancy is O((log X)^3). Summation gives the bounds on the retained segment. For P and C the omitted tail is at most N(X/2^J), since their per-label costs are <=1. Take X->infinity first and J->infinity second. This proves precisely the cross-height P and C limits stated in Section 1, without applying Lemma 2.1.

For the full unbounded costs in (E),(H), their fixed finite truncations pass by the same bounded-tail argument, and monotone convergence gives the constraint on every limiting distribution x_m. One must not assert a limsup bound for the untruncated initial-segment sum solely from this argument: escaping high-mass tails are not handled by a bounded-tail estimate. If a full finite-height cross-height moment bound is needed, use a smooth partition over all dyadic scales above a fixed threshold and sum the uniform estimates, with an upper collar (X,(1+epsilon)X), then let epsilon->0 and the threshold->infinity. This requires recording that additional uniform summation; it is unnecessary for the bounded merger and bad-label claims delivered here. Within a sharp dyad the finite smooth-cover argument already proves the full nonnegative-cost budgets.

## 7. Standard fallback and source contract

The robust geometric and pointwise statements (A)-(D), and the algebraic transfer of any valid finite moment certificate, do not depend on accepting Theorem 1's evaluated number. If Xu's new mixed moments or dual data are withheld, discard their numerical constants. The classical t=0 Bui-Heath-Brown detector moment input still gives

    limsup P <= 8/27,    limsup C <= 8/27,

because its optimal normalized residual has mean square 8/27 and is >=1-o(1) on every nonsingleton block; C<=P. If one also supplies the classical nonnegative Fejer pair statistic at support tending to 1, its total normalized pair sum is 4/3. Its within-block contribution is >= (1-o(1)) sum_labels m/N. Hence sum_labels(m-1)/N<=1/3+o(1), and C<= (1/2) sum_labels(m-1)/N gives the additional fallback limsup C<=1/6. This last assertion assumes that evaluated classical pair formula, not just RH plus (5).

No statement that RH or (5) alone gives o(N) nonsingleton labels is made. Neither exact-tie simplicity percentages alone nor the false implication Nd/N >= (1+Ns/N)/2 proves this transfer. The new ingredient here is the superpolynomial diameter plus Taylor and near-diagonal positivity argument.

## 8. Pinned sources and execution evidence

Source: `xu-2611.34546v3.txt`, SHA256 3b11b8e0d06d713bc9d977bbdaace7ce08e8eaa46c7db52466db84ee5fc95c3a. PDF SHA256 1243a1ccba4f6011755ddf5fd36cf463747090fb1478929b1709d318242a805f. Primary TeX read as data from Xu_simple_zeros.tex in the adjacent tgz to check the exact normalization and sign of Proposition 6.3(iii).

Precise source locations: Section 2.1/Lemma 2.1 text lines 315-337; mollifier and derivative detector 338-354; Lemma 3.1 and proof 618-659; second-order inequality and optimization 674-706; endpoint order 767-779; exact p0 and t 807-819; Section 6 letters, moment hypotheses and products 1159-1249; Lemma 6.2 and Proposition 6.3 1251-1329; Theorem 1 evaluated identity and endpoint passage 1349-1372; Section 7 residual 1385-1400. Section 7's packing improvement is not used or transferred here. Source line 1469 explicitly says Section 6 residuals were not controlled there, consistent with the distinction made in Section 5 above.

Run `python -IB hunts/grh_dispersion_ceiling/multiplicity_controls/cluster_transfer/check_transfer.py` from this repository. `checks.json` is actual captured stdout. The exact rational controls check multiplicity prices, a positive-gap Taylor fixture, the extra dual sign, and two adverse cases. These are small algebraic controls, not actual Xi numerics, proof-kernel verification, or independent verification of the preprint.
