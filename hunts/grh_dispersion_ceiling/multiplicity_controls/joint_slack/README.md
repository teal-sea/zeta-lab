# Common-vector complement slack in Xu Proposition 6.3

## Outcome

The old dual discards a nontrivial quartic polynomial on the **same** complex vector, not two independent scalar costs. We reconstruct that polynomial from every complementary PSD factor row and the lower-sign multiplier. An exact common-vector point with q=0 has complement cost less than 1/100000. Thus very small discarded slack is compatible with a double's pointwise sign constraints and both complete rank-one reshuffles. This is not a law matching the global moment table.

A rational local certificate gives a positive cost greater than 1/250000 on a specified complex box around that point, for arbitrary complex q with Re q <= 0. This supplies a quantitative common-population robustness inequality and an exact equality characterization. It is not a global SoS certificate, a full finite-Gram feasibility result, or a stronger unconditional bound. In particular whether a quarter of all labels can be doubles while matching the actual simultaneous moment tables remains unresolved. The old 0.288128641847 ceiling is unchanged.

## Fixed inputs and coordinates

Use RH and Xu v3 Proposition 6.3 with the fixed-parameter limiting arithmetic data as granted inputs, as in neighboring MERGER_DENSITY.md Section 2, mean_scale_transfer, joint_merger_cost and ordered_contacts. No upstream dual or moment-table validation is attempted. The source text is the supplied xu-2611.34546v3.txt, lines 1251-1329 and 1349-1365. The archive digest and JSON digest are pinned by the checker. Source Python is read only as data, never imported or executed.

The member anc/p9a/scratch/refit16.json has a compressed base with seven probes and constant v0=1. These are the rationally whitened coordinates used by the base factors. The large-family compression has first row (1,0,...,0), checked exactly. No inverse whitening is needed for this pointwise argument. Let

    v = (1,v1,...,v7),
    w = (vi vj : 0 <= j <= i <= 7) direct-sum (q),
    x = (Re(vi conjugate(vj)) : i >= j),
    y = (Im(vi conjugate(vj)) : i > j).

Define B, N, I as the rational factor-row matrices base.dual[1], base.dual[4], base.dual[6], each divided by base.den. Their shapes are 9 by 37, 12 by 36, and 10 by 28. These are respectively the multiplier for Ow-Y, the complementary real reshuffle, and the complementary imaginary reshuffle. All rows, including tiny rounded rows, are retained. The other multipliers act on the simple population or its detector-projection residual and have no discarded bad-population contribution. The upper-sign multiplier likewise has no bad-population term. The lower-sign multiplier is

    lambda = 88394823289/50000000000.

The complete discarded bad-population polynomial is

    C(v,q) = ||B w||^2 + ||N x||^2 + ||I y||^2 - lambda Re q.    (1)

Its degree is four in the real and imaginary probe coordinates and two in q. It uses actual products, not independent entries of an anonymous matrix. At a double Re q <= 0 in the limiting normalization. Therefore every term in (1) is nonnegative. At finite height replace this by Re q <= c0/L and charge lambda c0/L.

The exact equality characterization is

    C(v,q)=0 iff Re q=0, B w=0, N x=0, I y=0.                 (2)

This statement does not assert that the equality variety is empty. In particular a numerical search for a positive minimum is not proof of emptiness or coercivity. A real-factor representation gives ||Bw||^2=||B Re w||^2+||B Im w||^2; imaginary q is retained.

## Exact near-zero point

Take q=0, all probes real, and

    v = (1, -.74809696, 2.16447650, .05553651, 1.12709939,
            1.05605848, 1.16408824, -.48139732).

All decimals here mean exact rationals. The checker returns

    C = 715491801420042944664707595515566394180935057368353 / 10^56,
      approximately 0.000007154918014200429.

The denominator is also recorded without exponent shorthand in stdout.json. The B cost is approximately 0.000002878535144939345 and the real-reshuffle cost approximately 0.000004276382869261084; the other two costs vanish. This point respects v0=1, w=Sym^2(v) direct-sum q, the double sign, and both pointwise PSD reshuffles simultaneously. It is not a realization of all detectors or all arithmetic moments. Arbitrarily assigning F=0 to this point does not establish such a realization.

The scout used eight bounded least-squares starts and found approximately the same cost each time. That is floating evidence only. A quadratic supporting-function attempt failed: its real and imaginary quadratic blocks had negative eigenvalues. No global lower-bound conclusion follows from this failure or the scout.

## Rational complex-box lower certificate

Let c be the preceding real center, rho=1/1000000, v0=1 exactly, and |vi-ci| <= rho for i=1,...,7. Set d0=0 and di=rho otherwise. For each pair,

    |Re(vi conjugate(vj)) - ci cj|
      <= |ci| dj + |cj| di + di dj = eij.

For every rational row n of N, the triangle inequality gives

    |n x| >= max(|sum n_ij ci cj| - sum |n_ij| eij, 0).

Squaring and summing yields the exact lower certificate

    ||N x||^2 >=
      427582394593200734146788430973383547219448650500169 / 10^56
      > 1/250000.                                             (3)

This works on a complex box and for arbitrary q, not only real probe perturbations or q=0. Combined with Re q <= 0, (1) is bounded below by the same number. It excludes the equality face (2) throughout that box. More generally the displayed row formula is a fully explicit rational robustness certificate for any chosen box radius. Enlarging rho to 1 destroys this particular certificate, which is an exercised changed control, not a proof that C vanishes there.

## Arithmetic payoff and limits

The actual dual identity retains the expectation of the three complementary PSD costs. Consequently on the exact bad set, under the same granted limiting moment and residual budgets as the old dual,

    bad_label_mass + E_bad[||Bw||^2+||Nx||^2+||Iy||^2
                          -lambda Re q] <= U,
    U = 0.2872593316.                                        (4)

For double labels in the box, (3) charges an additional 1/250000 per label. In particular, if *all* bad labels are doubles in that box, their mass x satisfies

    x <= U/(1+1/250000).

For general contact populations use the already granted lower-sign multiplicity payment first, and retain the N cost separately:

    E_bad h(k) + (1/250000) mass_bad_box <= U.                 (5)

This is a common-population inequality, not a scalar refit. With the old alpha and beta blend it gives the conditional improvement

    J <= R - alpha mass_bad_box/250000,
    alpha=161000000000/172605176711,
    R=0.28812864184655439393834594780466374... .

For (5) on shrinking rather than exact contacts, use exactly the robust transfer and height-first limit order granted in the neighboring documents. This run establishes no new uniform transfer in changing probes. Since there is no positive lower bound on mass_bad_box, there is no unconditional improvement. Even the much stronger hypothetical global floor at the scout value would be far too small by itself to exclude x=1/4. The actual full simultaneous table feasibility question is still open in this artifact. Finite anonymous covariance feasibility, rank-one pointwise feasibility, and actual zeta-zero arithmetic are different assertions.

## Execution

Run `OPENBLAS_NUM_THREADS=1 python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/joint_slack/check_slack.py` from this repository. The deciding checker is stdlib-only. It authenticates the archive, reconstructs all rational rows, evaluates the full polynomial, checks (3), checks a nonreal point with nonreal q, and verifies all 2080 pairwise real/imaginary reshuffle identities. The changed-radius control must reject the retained floor. stdout.json and execution.json are actual execution receipts. probe.py is optional floating exploration and requires the already installed NumPy/SciPy.

### Source-data prerequisite

Set `XU_SOURCE` to the separately supplied Xu arXiv:2611.34546v3 `.tgz` archive before the optional command above. There is no default location or CLI override. Its SHA-256 must equal `e8be39aea5de9a9fd7bb31efd5e5904a3e041b1786d94d5568b4af63b2cb34e4` before any member is parsed. Members are read as data only, never extracted or executed. The [primary replay](../CONTACT_OVERVIEW.md#replay-and-evidence-grade) does not need the archive.
