# What a pair of close zeta zeros cannot hide

**Conditional research result, 30 December 2026.** The new result is conditional. It uses RH, the fixed-parameter arithmetic moments and evaluated dual attributed to Xu v3, the Young-based sampled-detector estimate and the transfers stated in the included notes. No claim of priority, independent analytic review, or a proof of density-one simplicity is made.

## Result

Count each zeta zero once for each unit of multiplicity. For each label in (T,2T], count the *other* labels within a/log T in this list. Take the large-height limit first, then let a decrease to zero. A double gives two labels with one partner each if it is isolated from other contacts. Two different zeros that approach each other fast enough can look the same in this measurement.

The [new calculation](contact_price/README.md) gives the upper bound **0.288128519585** on the limiting upper mean number of ordered partners per label. This also bounds the normalized excess `(Theta_U - N)/N` of the [prime expression](two_widths/README.md). It is not a percentage of multiple zeros. The gain exceeds 0.000000122244 compared with the same t = 9/5 calculation even using the more precise supplied source value. This does not optimize the choice of t.

**The part that matters beyond the decimal:** two individually nonnegative tests can miss interactions at particular distances. Their weighted sum has no common blind distance. A signed test, averaged over the actual zero labels, also puts a limit on how many pairs can have no further neighbor. The argument still works if the local slope is zero.

* Suppose a fraction p of all labels has exactly one close partner along a common subsequence. If p = 1/4, more than 7.04% of those selected labels have a further neighbor within 2.7 mean spacings. These are counts of labels, not distinct locations. The further neighbor need not be simple.
* For all fixed p > 0, the contribution forced by these additional neighbors is at least `p^(5/2)/(4 * 10^17)` in the normalized inequality. The stronger fixed-radius bound and this all-density bound are alternatives on the same sum, so take their maximum, not their sum.
* The remaining gap is substantial. In the numerical inequality at p = J = 1/4 with no larger clusters, the extra charge is about 0.00000005282. The available margin before charging it is about 0.03813. That comparison still passes. It shows a limit of the estimates, not that any such zeta population exists. The missing step is an arithmetic constraint that rules out a fixed positive density even when the other labels cluster too.

## Why changing t alone cannot recover this gain

Here is a counterexample to the **old scalar inequalities** yielding the new number, even with every real refit t simultaneously. It is not a proposed configuration of zeta zeros. Use the fixed profiles and the definitions in [Ordered contacts, sections 1 and 3](ordered_contacts/README.md).

Let `x_k` be the fraction of labels with exactly k other close labels. Put `x_1 = 0.27314722`, `x_2 = 0.00749071`, `x_0 = 0.71936207` and all others zero. All three are exact decimals. The old linear cost is `x_1 + (1 + lambda/2) x_2 = 0.2872593298675914519`, below even 0.28725933158112038, the stringent end of the supplied allowance bracket. The difference between the old square allowance and the cost is

    V(t) - x_1 - x_2(1+t/2)^2 = A t^2 + B t + C,
    A = delta - x_2/4,   B = -2 delta t0 - x_2,   C = 8/27 - x_1 - x_2.

With the recorded rational delta and t0, `A > 0.0048` and `C - B²/(4A) > 0.0000000029`. Completing the square proves the claim for every t, not a grid. Yet `J = x_1 + 2 x_2 = 0.28812864`, strictly above the new bound. Thus the spatial step excludes a population that no combination of just those earlier scalar bounds excludes. This does not address other kernels or the full arithmetic moment matrices. [Exact rational comparison](contact-scalar-comparison.json).

## Reading order

1. [Contact price](contact_price/README.md): main derivation and hypotheses. [Exact values](contact_price/stdout.json).
2. [Arithmetic neighborhood](contact_environment/README.md) and [two spatial tests](mixed_neighbors/README.md): why the same population must pay and how the unbounded count is handled.
3. [Slope test](transverse_contacts/README.md), [common-vector test](joint_slack/README.md), [one-kernel test](neighbor_slack/README.md): earlier approaches and what gets through. The one-kernel gain is below the precision lost by rounding the source input.
4. [Earlier synthesis](MERGER_DENSITY.md): definitions, dependency map, and distinction between the moving-width statistic and the stronger height-first limit. Its original constants are historical.

## Replay and evidence grade

From the repository root, using Python 3.11 or later, the primary checks require only the standard library:

```sh
p=hunts/grh_dispersion_ceiling/multiplicity_controls
python3 -IB "$p/contact_environment/check_environment.py"
python3 -IB "$p/contact_price/check_price.py"
python3 -IB "$p/contact_price/check_scalar_comparison.py"
(cd "$p" && sha256sum -c PUBLIC_SHA256SUMS)
(cd hunts/grh_dispersion_ceiling && sha256sum -c PHASE_SHA256SUMS)
```

Compare the captured [primary stdout](contact_price/stdout.json),
[neighborhood stdout](contact_environment/stdout.json), and
[comparison stdout](contact_price/scalar_stdout.json). The comparison checks
exact rational arithmetic and rejects a changed population; completing the
square covers every real t, rather than a grid. The [fixture](contact-scalar-comparison.json)
records exact fractions and display-only decimals.

The main check imports neighboring interval definitions, not their main routines.
No upstream code is included, imported or executed. The finite arithmetic and
interval enclosures support the ordinary conditional analytic derivation; they
do not establish its assumed arithmetic moments, RH, or the sampled-detector
transfer. No independent analytic review or proof-kernel replay is claimed.

### Optional source-data checks

The optional `joint_merger_cost/check_joint.py`, `joint_slack/check_slack.py`,
and floating `joint_slack/probe.py` require an explicit `XU_SOURCE` environment
variable naming a separately obtained `.tgz` source archive for
[Xu, arXiv:2611.34546v3](https://arxiv.org/abs/2611.34546v3).
They check SHA-256 `e8be39aea5de9a9fd7bb31efd5e5904a3e041b1786d94d5568b4af63b2cb34e4`
before reading members as data. They neither extract nor execute source code.
There is no default location. The optional floating scout requires NumPy/SciPy;
it is not needed for the primary checks or the separation comparison.
[Young's continuous mollified second-moment estimate](https://arxiv.org/abs/1002.4403v1)
is the source input. The fixed-support extension and sampled-detector transfer
are derived here in [the mean-scale transfer](mean_scale_transfer/README.md).

[Original file digests](ORIGINAL_SHA256.json) identify the frozen pre-conversion
inputs. Historical execution receipts are retained as such. Their source digests
are not claims about the converted bytes. Public manifests and
[public replay evidence](PUBLIC_REPLAY.json) identify and test the public files.

## The doors

**Active constraints.** At the stated intersection the square-only line
`J <= r+q p` and center-price line `J <= R-m(p-d)_+` bind. The square-only
line receives weight `m/(q+m)` and the center-price line receives weight
`q/(q+m)`. These are the shadow prices of the two constraints, not evidence
that the kernel family is optimized.
The original Xu dual fixes the source budget. The maximum in F(p) charges
one exterior account once, not three times.

**Frozen constants.** The source t=9/5, profiles and lambda, alpha/beta,
rounded U and supplied unrounded allowance bracket, h=4/25, t_env=7/2000,
radius 27/10, floor 3/10^6, tail start 32, global floor 10^-14,
and all-density scale h=sqrt(p)/10 are fixed, not jointly optimized.
The density-zero route still requires a new arithmetic estimate.
Changing t, profile, radius or signed bump has a genuine trade between
source allowance and exterior payment; raising a floor also tightens its
interval proof obligation. Compact/tail cutoffs and arithmetic precision
are proof choices, not new asymptotic information.

**Information class.** Repricing fixed kernels and varying these constants
stays inside the granted moments. The every-refit population separates the
new spatial constraint from all the old scalar t-budgets with the fixed
profiles, not from other kernels or full moment matrices. A bound that
forces every positive contact population to disappear, even when other
labels cluster, needs additional arithmetic control not established here.
This is an ordered-contact and energy ceiling, not a new proportion of
simple zeros, an upstream proof, or a literature-wide optimum.
