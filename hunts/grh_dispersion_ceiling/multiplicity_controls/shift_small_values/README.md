# Two horizontal shifts and collapsing labels

Status: ordinary analytic implication and a quantified failure of the available arithmetic input. No o(N) assertion for actual zeta labels is proved. No simplicity or GUE assumption, no novelty claim.

## Outcome

A fractional moment of the **completed two-shift ratio** gives a direct, overlap-safe bound on every label having a nearby partner, including exact doubles and arbitrarily high multiplicities. The useful absolute exponent is p > 1/2, or negative-moment parameter k = p/2 > 1/4. The especially natural interval is 1/2 < p < 1, since a simple line zero remains locally integrable there.

The missing arithmetic estimate is a joint ratio estimate with cancellation of the common bulk. BFH's separate negative moments do not supply it. Even in their sharp range, Holder plus positive moments costs a positive power of log T. Clipping alone removes neither that loss nor the need to pay for overlapping label intervals. The result below is a non-circular sufficient implication, not a relabeling of the desired count as a derivative or a moment already estimated.

## 1. An overlap-safe label detector

Assume RH and the even paired canonical product for Xi, exactly as in neighboring `peak_branch_bridge/README.md` (5)-(10). Let L = log T, fix c > 0, and set H = c/L, h = a/L, 0 < a < c. For real t define

    R_a(t) = |Xi(t+iH)/Xi(t+ih)|
           = product over all signed zero labels gamma
             sqrt(((t-gamma)^2+H^2)/((t-gamma)^2+h^2)).       (1)

Every factor is at least one. Paired compact convergence and the convergent nonnegative logarithmic tail justify (1), including multiplicities. There is no derivative estimate and no unknown lower bound for a residual product. Define B_T(h) to be the number of labels gamma in (alpha,beta) having a **different label** within distance h, even when both labels have the same ordinate. Take I_T = [T-2,2T+2], which contains their h-windows for large T. Set

    M_p(T,a) = (1/T) integral over I_T R_a(t)^p dt.

For p > 0 write r = H/(sqrt(5) h), and suppose r^p >= 2. Then

    B_T(h) <= r^(-2p) h^(-1) integral over I_T R_a(t)^p dt. (2)

Proof, including overlaps: let k(t) be the number of bad-label windows [gamma-h,gamma+h] containing t. If k(t) >= 1, a partner of one active label lies within 2h of t. Thus the number n(t) of all labels within 2h is at least max(2,k(t)). Their factors in (1) are at least r. For q=r^p >= 2,

    R_a(t)^p >= q^max(2,k(t)) >= (k(t)/2) q^2.

The last inequality follows from 2^(k-2) >= k/2 for integer k >= 2; k=1 is immediate. Integrate and use integral k(t) dt = 2h B_T(h). This pays the complete incidence multiplicity, not just the union of intervals. Additional distant labels can only help.

Since N ~ TL/(2pi), equation (2) gives, with a fixed a and height tending to infinity,

    limsup B_T(a/L)/N
      <= 2pi * 5^p * c^(-2p) * a^(2p-1)
         * limsup M_p(T,a).                              (3)

The same conclusion holds if the right side is infinite, but is then useless.

### Precise sufficient theorem

If for some fixed 1/2 < p < 1 and c > 0,

    limsup_(T to infinity) M_p(T,a) = o(a^(-(2p-1)))
                                                   as a down to 0,   (4)

then the fraction of labels in any collection of nonsingleton collapsing consecutive-label blocks of diameter o(1/L) tends to zero, including exact ties. More generally an upper bound C a^(-beta), beta < 2p-1, gives an upper density O(a^(2p-1-beta)). The height limit is taken first at every fixed a. A bounded moment uniformly in a suffices but is stronger than needed.

Apply this to the eta=2 blocks in the supplied bridge. Their diameter is O(L delta_*), with delta_* = 4 sqrt(2) pi L^(-1) exp(-L^2/(12A)). Hence L times their diameter tends to zero. Alternatively every label in a nonsingleton block already has an adjacent label within delta_*, including ties. For any fixed a these labels belong to B_T(a/L) at sufficiently large T. The bridge gives R_Q(r) <= sum_blocks (m-1) <= number of labels in nonsingleton blocks, for regular r <= exp(-L^3) under its explicit height hypotheses. Thus (4) would give R_Q(r)=o(N) uniformly over those regular radii. Without (4), no such conclusion is established here.

## 2. Why the exponent threshold is exactly 1/2 for doubles

A zero of multiplicity m contributes a factor of order (H/h)^m on a window of width h. Its p-moment contribution is of order h^(1-mp), with H fixed in the local comparison. For a double the amplification is h^(1-2p). Below p=1/2 it vanishes; at p=1/2 it is of constant order on that window; above p=1/2 it diverges. Integrating a double over the larger window h < |t-gamma| < H adds a logarithm at the threshold. Thus p=1/2 can still be useful with a separate little-oh or logarithmic bound, but the power gain in (3) requires strictly p>1/2. For simple zeros, the limiting singularity |t-gamma|^(-p) is integrable for p<1. These are local facts, not uniform bounds for the full zeta ratio.

In BFH notation the negative moment alone would use k=p/2, so the double threshold is k>1/4, NOT k>1/2. BFH does include this exponent interval. The obstruction is not an absent exponent in Theorem 1.1.

## 3. What the actual BFH estimates give

Primary source: Bui, Florea, Heycock, *Small values of the Riemann zeta-function near the critical line*, arXiv:2610.27591v1, https://arxiv.org/abs/2610.27591. Read-only local text: `bfh-2610.27591.txt`.

Theorem 1.1, text lines 100-114, gives I_(-k)(alpha,T) << alpha^(-k^2) for 0<k<1/2 in its sharp range 1 << alpha log T << log log T, and only (log T)^O(1) for (log log log T)^(-d) << alpha log T << 1, 0<d<1. Theorem 1.2, lines 118-135, extends a much weaker bound at k=1/2 as far as alpha log T >= C_epsilon/(log log T). Theorem 1.3, lines 143-150, has k>1/2 only at alpha >= C(k)/((log T)^(1/(2k)) log log T), much farther right than 1/log T. Theorems 1.7-1.8, lines 344-369, concern alpha log T bounded below and deviations V proportional to log(1/alpha). They are not uniform estimates for the microscopic ratio (1).

Completion is harmless at fixed a,c. Functional symmetry, conjugation, and uniform Stirling give on I_T

    R_a(t) = exp((H-h)/2 * log(t/(2pi)) + O_c(1/T))
             * |zeta(1/2+H+it)/zeta(1/2+h+it)|.          (5)

One can replace the displayed O_c(1/T) by a looser o(1) without changing anything. The elementary polynomial factors in xi contribute still smaller errors. The exponential in (5) tends to exp((c-a)/2), not to a power of T. Thus completion does not cause the arithmetic loss below.

Let u>1, v=u/(u-1), and require pu<1. Holder uses BFH at k=pu/2<1/2 and the RH positive-moment bound of exponent (pv)^2/4. BFH's introduction, lines 321-330, explicitly records Harper's sharp positive-moment upper bounds. Wherever the sharp BFH estimate applies at h, these inputs give

    M_p(T,a) <<_(p,u,a,c) L^D,
    D = p^2 (u+v)/4 > 0.                               (6)

The negative factor more explicitly pays a^(-p^2 u/4), in addition to its L exponent, when its implied constant permits this parameter display. For the very small fixed-a region covered only by Theorem 1.1 (1.2), the guaranteed conclusion is merely M_p <<_(p,u,a,c) L^C for an unspecified C>0. We do not silently promote (1.2) to its conjecturally sharp form.

Even granting the sharp form at every fixed a, for p>1/2 the constraint 1<u<1/p forces

    inf D = p/(4(1-p)),

approached as u increases to 1/p, never attained using k<1/2. Example: p=3/4, u=5/4, v=5, k=15/32 gives D=225/256, with the formal infimum 3/4. Equation (3) then supplies only O_(a)(a^(1/2) L^(225/256)), which does not survive the height-first limit. Optimizing p down to 1/2 leaves inf D down to 1/4 while the scale gain 2p-1 vanishes. No choice makes the log-height loss disappear.

Taking h equal to the actual cluster width is worse: hL is at most O(L exp(-L^2/(12A))), below the smallest BFH shifts by an exponential-in-L^2 factor. One cannot use a height-dependent constant or swap the height-first and scale limits to repair (6). The very small-value arithmetic genuinely does not prove (4).

## 4. Clipping and bulk cancellation: what survives

Comparing two shifts cancels the low-prime/common bulk in the observable, and (1) proves a uniform lower contribution without derivative losses. This is a real improvement in the geometric transfer. It is not a theorem estimating the remaining arithmetic average: Holder in (6) deliberately destroys exactly that correlation.

For an upper cap K, define F_K(x)=min(exp(px),K). It is pK-Lipschitz. For h<h0<H, put X_h=log R_h. The product gives X_h >= X_h0 and the exact nonnegative difference

    X_h-X_h0 = (1/2) sum_gamma
             log(((t-gamma)^2+h0^2)/((t-gamma)^2+h^2)).   (7)

Consequently

    0 <= F_K(X_h)-F_K(X_h0) <= pK (X_h-X_h0).           (8)

The single-label whole-line integral in (7) is exactly pi(h0-h). This identifies the bulk transport cost before any arithmetic estimate. It is not legitimate to sum these whole-line integrals over infinitely many labels without localization. In the bulk of a dyadic window the density main term of the average in (7) is (h0-h)L/2. Even granting that main term without errors, a cap K comparable to (H/h)^(2p) gives, after the power transfer, a cost of order (h0 L)/(hL). Thus direct transport from an accessible shift much larger than the target shift is not a small error. For a fixed target a, an accessible h0L tending to zero can eventually be smaller than a, but that ordering offers no upper transport bound for X_h; monotonicity runs the other way.

There is a second, independent trap. The uncapped inequality k(t) <= 2 r^(-2p) R_h(t)^p does NOT remain valid after capping R_h^p at r^(2p): a dense group can have arbitrarily large k while the proposed right side is at most two. The executed six-tie changed case rejects this inference. The bridge's unit bound restores only k(t)=O_A(L), with an extra L loss.

A cleaner conditional clipped variant is possible if one separately supplies a local second-count estimate

    integral over I_T k(t)^2 dt <= C h N,               (9)

uniformly at the fixed small scales considered. Set K=r^(2p). The support of k lies in {R_h^p>=K}. Cauchy and (9) give

    2h B_T(h) <= (C h N * T E[min(R_h^p,K)]/K)^(1/2),

so (B_T(h)/N)^2 <= O_C(a^(2p-1) E[min(R_h^p,K)]).

This explains precisely what an overlap-safe clipped arithmetic theorem would need. Equation (9) is an additional input here, not a consequence of the unit bound alone. The simpler uncapped theorem (2)-(4) does not assume it. Neither version is established for actual zeta by the BFH statements cited above. Boundedness by K alone is useless: it gives a divergent O(1/a) bound after the transfer.

## 5. Executed controls and limits

`check_shift.py` uses only the standard library. It checks exact rational Holder exponents, the full-product pointwise detector on three multi-label configurations, and midpoint quadrature on a four-label polynomial with two exact doubles. Changing p from 3/4 to 3/8 reverses the small-window scaling; p=1/2 supplies the threshold control. A sixfold tie rejects naive clipping without occupancy payment. The separated-simple case has no active bad-label windows and is explicitly reported as null, not as a numerical positive margin.

Reproduce from the repository root:

    python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/shift_small_values/check_shift.py

`checks.json` is actual captured stdout. These are finite floating scouts plus exact rational arithmetic, not interval enclosures, zero computations, a proof-kernel check, an independent review, or evidence that (4) holds. The analytic implication is the written proof above. No actual zeta moment was numerically estimated. The first open arithmetic target is (4), or its occupancy-safe clipped counterpart, with cancellation of the common bulk at fixed a before a tends to zero.
