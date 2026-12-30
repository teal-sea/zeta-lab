# What can the phase of a prime sum tell us about simple zeros?

This is an exploratory study. Its two limits are distinct: a fixed prime cutoff at exponent $9/10$, and an auxiliary calculation that sends the exponent to one **after** the height goes to infinity. The first is the main question. Read the [results and limitations](RESULTS.md) before using either calculation.

```huntspec
id: grh_dispersion_ceiling
question: At fixed exponent 9/10, can the weighted imaginary mean square at zeta zeros be bounded below by 7/50 in the limit?
frontier: Under RH the specified short linear data force 1/400. The conditional 7/8 detector baseline uses additional long-mollifier moments.
proposed_attack: Retain the sign of the prime versus prime-product correlation and bound its difference from a smooth singular-series reference.
dead_routes:
  - Extending the short-product pairing rule to a square outside its support.
  - Replacing an oscillatory signed kernel by a fixed-factor bound for each sign separately.
  - Treating a smoothed singular-series asymptotic as an unsmoothed constant plus a vanishing remainder.
required_oracles:
  - Exact rational substitutions for the fixed and limiting cutoff inequalities.
  - An explicit covariance construction matching all declared linear tests.
  - Direct exponential and sine calculations with the same pinned ordinates for the finite diagnostic only.
  - The unsmoothed odd-integer jump and the reversed Fourier phase as negative controls.
kill_conditions:
  - A claimed consequence of the linear averages fails on a law with those averages.
  - A proposed improvement depends on a prime-product bound outside the proved support or on an unbounded error.
  - A numeric comparison is used as a statement about arbitrarily high zeros.
agents_may:
  - Derive bounds, construct controls and record reproducible diagnostics in this hunt.
agents_may_not:
  - Assume simple zeros or promote the comparison series to the actual correlation.
  - Claim novelty, a proof of RH or a new proportion for zeta from the finite checks.
```

The numerical sample is a cached scan, not a census of zero multiplicities. The user of the asymptotic argument must keep RH, the signed-correlation condition and the separate long detector inputs explicit. No large computational search is required for replay.
