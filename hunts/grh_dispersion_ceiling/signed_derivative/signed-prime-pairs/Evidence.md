# What was tested and what the tests can establish

The primary analytic problem is the unrotated signed correlation in [SCOPE.md](SCOPE.md). It was isolated in the [preceding calculation](../derivative-gain/README.md). The formal prediction for the simple-zero score above three quarters is not an input here.

## Analytic routes

The sharp-window proofs were developed separately from the same question. They have different strengths. The [character argument](attached/README.md) gives any fixed logarithmic saving per dyadic block with a logarithmic margin below the transition. The [spacing argument](transition/README.md) is insensitive to which eligible triples are retained and crosses the transition by a logarithmic factor. It does not require the character proof. The [factor regrouping](regroup/README.md) uses more arithmetic structure to go past it by a power at the smaller end of the prime range. A bound for the complete character sum averaged over rotations is a [different result](Rotation.md), not a way to include the untreated terms of a fixed rotation.

The analytic notes here are ordinary working derivations, AI-assisted, using classical sieve and character-sum inequalities, not formal proof-kernel replays or independent external reviews. No novelty is claimed. Intermediate exploratory drafts that contained errors or incomplete bounds are excluded from this public record.

## What the numerical comparison means

The [eight-height computation](finite/README.md) takes a different unit multiplier for each conductor, enumerating all choices at each one to compute the variance for the independent product distribution. It does not draw random samples. It preserves all the residue weights together at a conductor. For the complete projection, averaging over a single shared unit has the same second moment. This fails in general for the individual divisor bands. The [cross-check](rotation-cross-check.json) gives numerical examples of that distinction.

The extra height 3072 and the intermediate 12288 are not powers of two. Across heights there were 5,832,526 eligible conductor and product pairs, not that many distinct zeta zeros. At six heights the absolute value of the full signed sum was smaller than the control root-mean-square. At 2048 and 16384 the ratios were 1.242 and 1.092. The signs changed three times. This comparison does not imply a decay rate, unusual cancellation, or a statistical test of the Riemann hypothesis. All measured numbers are [in the CSV](measurements.csv). The measurements use $\log(T/(2\pi))$ in the denominator, whereas the analytic estimates use the asymptotically equivalent $\log T$ for order comparisons.

At the largest measured height the three divisor bands contributed $+10.01065$, $+56.71422$ and $-152.69260$, respectively. These sum to $-85.96774$. The last band means $d>\sqrt{pY}$, not the narrower remainder of the analytic estimates. Even conductors cancel only after adding the bands, and each bin shares its rotation with the others at a fixed conductor.

## Reproduction

Keep the two sibling directories `signed-prime-pairs/` and `derivative-gain/` together. The former contains this calculation. The latter is the prior result and supplies the checked window evaluator, independent tiny character oracle and capped launcher. See [the finite instructions](finite/README.md) for running in a fresh copy. The prior evaluator's height guard was not raised. The new implementation sieves only to the largest possible second prime. The passing production and control captures remain alongside their run receipts. The retained Python programs test partitions, finite identities, exponent accounting and arithmetic examples; none establishes the analytic inequalities by sampling.
