# Joint population cost for superpolynomially tiny mergers

## Outcome and evidence grade

Conditional on RH and the **cluster-transfer inputs below**, uniformly for regular
`0 < r <= exp(-(log T)^3)`,

    limsup R_Q(r)/N <= 718148329/5000000000 = 0.1436296658.

This controls total critical order, including critical value zero and shrinking
positive-gap mergers. It is not a bound merely on distinct critical values.
The gain over the loss `1 - 0.8536823046` in Xu's displayed distinct-zero theorem
is exactly `3360037/1250000000 = 0.0026880296` of all labels.

The mechanism is not just blending Xu's final proportions. Keeping the full
Section 7 residual square gives `0.144653383724198366...`. Pricing the unused
multiplicity margin in the **actual Section 6 rational dual** improves this to
`0.1436296658`. Section 6 alone then attains the best scalar joint bound available
from these two budgets. No new exact-distinct-site result is claimed. In
particular, stronger public exact-site proportions would not by themselves
control shrinking positive gaps.

Grade: ordinary analytic implication conditional on explicitly listed robust
transfer lemmas; exact rational scalar verification. The local script does not
verify the analytic transfer, re-evaluate Xu's full dual, or kernel-check a proof.
Neither RH nor Xu's exact-multiple statements
alone are silently identified with the needed shrinking-cluster statements.

## Sources and pinned inputs

* `../peak_branch_bridge/README.md`, equations (5)-(10), supplies Q, the unit-count
  constant A, the boundary margin, and the geometric confinement.
* Yuanda Xu, *Simple zeros of the zeta-function*, arXiv:2611.34546v3,
  source text `xu-2611.34546v3.txt`.
  Theorem 1 is the safely truncated rational `p_H = 0.7127406684`.
  Equations (4.4), (7.1), Appendix A give exact p0 and t used below.
  Proposition 6.3(iii), its dual identity preceding (6.4), and Section 6.6
  specify the higher-degree certificate.
* Supplied ancillary archive
  `xu-2611.34546v3.tgz`,
  SHA256 `e8be39aea5de9a9fd7bb31efd5e5904a3e041b1786d94d5568b4af63b2cb34e4`.
  Read with `tarfile.extractfile`, not extracted or executed. The JSON member
  `anc/p9a/scratch/refit16.json` has SHA256
  `443704d4e4f5f315335749419730a5d726bf8a3eecce23b3f63cd22a0a20f164`.
  Its `base.signs = [1767896465780,1]`, `base.den = 1000000000000`.
  Thus the lower-sign multiplier is exactly

      lambda = 88394823289/50000000000 > 2/3,
      beta   = 1/1000000000000.

  `anc/p9a/fourth.py`, read as text, appends the scalar constraints in the
  order `X[0,r]>=O[0,r]`, `X[0,r]<=X[0,0]/2`; its constant includes
  `lam*O[0,r]`. `anc/p9a/subspace.py:29-51` retains the same multiplier in
  the lifted certificate. `verify_best.py` explicitly associates
  `refit16.json` with the longer published record. This resolves both the
  sign and the factor of two: lambda multiplies the **scalar** lower
  constraint, not twice that constraint. Symmetrizing the off-diagonal
  matrix entry does not double its scalar pairing.

No dependency installation, external compute, downloaded-code execution, or
literature novelty search was used.

## Geometry and normalization

Use exactly the bridge's Q, N, L=log T, b=pi/L and eta=2 cutoff

    delta_* = 4 sqrt(2) b exp(-L^2/(12A)).

Order all labels with multiplicity. Split only at gaps at least delta_*.
Ties are kept together. Write n_m for the number of size-m blocks and
`x_m = m n_m/N`, for m>=2; use the corresponding label-weighted version
when applying smoothed moment formulas. Put

    X = sum_(m>=2) x_m,
    C = sum_(m>=2) (1-1/m) x_m.

Singletons have zero merger charge, not negative charge. By (8)-(10),

    R_Q(r)/N <= C.

This inequality, unlike equality, does not require every block to have merged
at the chosen r. It counts m-1 per block and includes exact ties.

The unit count (5) ensures m=O(AL) and block diameter O(AL delta_*).
For example, if a block had more than the unit-count bound's O(AL) labels,
its first O(AL)+1 labels would span less than one unit for all large T,
contradicting (5). This avoids assuming a diameter bound before proving it.
The diameter is smaller than every fixed power of T^(-1). Therefore a
polynomial-in-T Taylor/growth bound can make a fixed detector negligible
on **every** non-singleton block, even when its labels are all simple.
But that detector assertion and the moment-transfer errors must still be
proved, not inferred from exact multiplicity.

## Exact analytic transfer conditions

All statements below use the **same blocks, weights, and good/bad partition**.
Good means singleton block, not simple zero in the original divisor.
At fixed admissible `theta < 1/2 < psi < 1`, let T tend to infinity first.
Only afterwards let `(theta,psi)` tend to `(1/2,1)`. Freeze detector and dual
coefficients before the height limit. The bridge's log(T) and Xu's
log(T/(2pi)) differ by O(1); this scale change must be carried in the transfer.

**H, full higher-degree transfer with sign slack.** For Xu's lifted `refit16`
coordinate vector w, put `Y = Re E[1_good w w*]`, p=1-X.
The PSD, detector projection, and real/imaginary reshuffle constraints
of Proposition 6.3(i),(ii),(iv) hold with errors whose pairing with the fixed
rational dual is o(1). The ordinary moment matrices and their coefficient-error
majorants are unchanged to o(1). Crucially, the transferred sign constraint is

    Y_0q >= E Re q_H + (1/2) sum_(m>=2) (m-2)x_m - o(1),
    Y_0q <= p/2 + o(1).

A sufficient input is uniform `F_j=o(T^-K)` on bad labels for every fixed K
needed by the finitely many pairings, and the pointwise explicit formula
`Re q_H <= 1-D_H/2+O(1/L)`, with `D_H >= m-o(1)` on each size-m block
and `D_H>=1` on every label. The kernel is that of **Section 6.6**, not
Section 7's g_star. Sum all errors against the actual dual. In particular,
a transfer proving only `X <= 1-p_H+o(1)` loses the decisive margin and
is insufficient for the strongest result here.

**S, full Section 7 residual-square transfer.** For the fixed optimal
Section 4.4 detector F0 and witness t, use `rho0=1-F0-t q0`, the Section 7
kernel g_star, and its own D0. Require

    E |rho0|^2 -> 1-kappa(theta,psi),
    kappa(theta,psi) -> p0,
    Re rho0 >= 1+t(m-2)/2-epsilon_T  on every bad label,

where `epsilon_T -> 0` uniformly. Since the lower main term is at least one,
`|rho0|^2 >= (1-o(1)) [1+t(m-2)/2]^2` uniformly. This relative form
handles unbounded m=O(L) without improperly summing O(m) absolute errors.
The total norm budget then gives the square constraint below, with no
unproved fourth moment of the long witness. An equivalent sufficient lemma
may give the summed square inequality directly.

**W, weights and boundaries.** The above inequalities must transfer to the
unweighted dyadic Q population with o(N) endpoint error. Fixed smooth
nonnegative weights may be removed by partition/approximation only with
common summable bounds. The endpoint margins in the bridge cost O(L)
labels. State this transfer rather than applying an exact-site initial-segment
proportion directly to Q. The present theorem is conditional on W as well as H
and S. The strongest ceiling needs H and W; S supplies the independent
square-blend comparison, not an additional essential premise.

## First improvement: keep the full square and optimize every size

Let U=1-p_H and V=1-p0. With

    p0 = 3413914900541438580624509235808381477124808899103359
         /4826245010227457178772530978845119244788120650314257,
    t  = 3565611778673678790271393717091077324800000000000000
         /4826245010227457178772530978845119244788120650314257,
    c_m = [1+t(m-2)/2]^2,

H without its multiplicity slack and S give `sum x_m<=U` and
`sum c_m x_m<=V`. Define `sigma=1/[6(c_3-1)]`. For every integer m>=2,

    1-1/m <= 1/2 + sigma(c_m-1).

There is equality at m=2,3. For m>=3, divide by m-2: the assertion is
`1/(2m) <= sigma[t+t^2(m-2)/4]`. The left side decreases and the right
side increases, with equality at three. This proves the entire infinite
integer tail, not just a finite truncation or a triple-only guess. Consequently

    C <= U/2 + (V-U)/[6(c_3-1)]
      = 0.144653383724198366... .

This is the exact optimum of the relaxed two-budget population problem:
`x_3=(V-U)/(c_3-1)` and `x_2=U-x_3` are nonnegative and attain both
budgets and the objective. Linearizing the square would instead give
`0.144842463468431504...`. Neither is simply the minimum of the separate
bounds. Decimal ellipses here are diagnostics; exact fractions drive all tests.

## Decisive improvement: price the actual higher-degree sign multiplier

Write the exact dual identity as p=c plus nonnegative constraint pairings plus
the small coefficient residual. Under H, the lower-sign pairing contributes at
least `(lambda/2) sum(m-2)x_m`. Retain the same old absolute residual
majorant; do not assume it vanishes or retune it favorably. Since the published
lower bound is p_H, the strengthened higher constraint is

    sum h_m x_m <= U+o(1),   h_m=1+lambda(m-2)/2.

The Section 6 slack was discarded in the published simple-zero proportion,
but becomes a genuine high-multiplicity charge for this population problem.
For all m>=2 the exact identity

    h_m/2 - (1-1/m) = (m-2)[lambda/4 - 1/(2m)] >= 0

holds because lambda>=2/3. Hence

    C <= U/2+o(1) = 0.1436296658+o(1).

This is stronger than the square blend, and than Xu's displayed distinct-site
loss. It is already the optimal joint scalar inequality using S and the
strengthened H: the abstract population `x_2=U`, all other `x_m=0`, is
feasible because `h_2=c_2=1` and `U<V`, and has C=U/2. This is a
**scalar-relaxation witness**, not an assertion that zeta realizes it or that
the full moment matrix admits it. No theorem about realizable spectra is
inferred from this witness.

## Further slack tried, and the remaining gap

1. The square retention is a strict, quantified gain over its tangent bound.
   After the actual Section 6 multiplier is priced, the square is slack at the
   all-double population, so no additional saving follows from these two
   scalar constraints, even using every m rather than only m=2,3.
2. The pointwise explicit formula gives the still stronger constraint

       X + (lambda/2) sum(m-2)x_m
         + (lambda/2) E_bad(D_H-m) <= U+o(1).

   Its last term charges nearby singletons as well as other clusters and is
   asymptotically nonnegative: the proved bound is D_H>=m-delta_T,
   with delta_T superpolynomially small, not D_H>=m exactly. It is not
   estimated further here. Xu's Section 7 triple-packing lemma
   concerns g_star; applying its `b1` unchanged to Section 6.6's different
   kernel would be invalid. A verified positive lower bound for this
   **higher-kernel** cluster-neighbor term is a concrete route below U/2.
3. Mixed residual/short-letter constraints might exclude the abstract double
   population, but that requires the actual joint Gram or PSD input. Neither
   separate scalar budgets nor an uncomputed cross correlation does so.
   The known upper-sign multiplier beta is positive but only 10^(-12);
   without a population lower bound on its additional neighbor term, it also
   gives no numerical saving here.

Thus the main remaining analytic gap is H and W for shrinking positive gaps,
owned separately, not the exact rational optimization. Beyond this conditional
ceiling, the next mathematical target is a positive aggregate lower bound for
`E_bad(D_H-m)` at the higher-degree double-dominated equality face.

## Reproduction and tests

From the repository root:

    python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/joint_merger_cost/check_joint.py

`checks.json` is captured raw stdout. The script uses only stdlib, one core,
no subprocess or network, and reads archive members solely as data. It verifies
archive/member provenance, exact signs and normalization text anchors, 10,000
integer sizes, both explicit optimal populations, and rejection of the old
square-blend optimizer by the stronger constraint. Infinite-size validity is
the algebraic proof above, not inferred from those 10,000 checks.

Adverse controls: reverse the multiplier sign, and lower lambda to 1/2. Both
must reject the half-mass charge at m=3. A changed feasible double/triple
population at lambda=1/2 then satisfies **both** budgets while exceeding U/2,
showing that the margin threshold is substantive, not just a display check.
Full upstream dual recomputation and independent analytic review were not run.

### Source-data prerequisite

Set `XU_SOURCE` to the separately supplied Xu arXiv:2611.34546v3 `.tgz` archive before the optional command above. There is no default location or CLI override. Its SHA-256 must equal `e8be39aea5de9a9fd7bb31efd5e5904a3e041b1786d94d5568b4af63b2cb34e4` before any member is parsed. Members are read as data only, never extracted or executed. The [primary replay](../CONTACT_OVERVIEW.md#replay-and-evidence-grade) does not need the archive.
