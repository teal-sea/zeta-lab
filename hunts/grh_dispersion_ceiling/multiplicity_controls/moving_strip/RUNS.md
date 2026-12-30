# Execution and limits



## Reproduction

From the repository root:

```
python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/moving_strip/check_moving_strip.py
```


The final source was executed twice. Raw process stdout is `stdout.json` and `replay.json`. Both exited 0 and reported PASS: 1592 exact-and-numeric assertions, seven changed controls rejected, eight finite multisite root diagnostics. Deterministic JSON fields were compared exactly after deleting only elapsed_seconds and max_rss_kib; they matched. Recorded runtime was 0.071335 seconds with 12248 KiB peak RSS, then 0.058356 seconds with 12320 KiB peak RSS. There were no failed executed checks. Earlier developmental executions also passed, but are not the final-source evidence.

Exact checks include the two-site quadratic critical numerator, rational Rouche circles, multiplicity derivative order, overlap monotonicity polynomial and tails, finite incidence/Cauchy inequalities and the rare-heavy-cluster obstruction. Floating diagnostics use bisection and Newton, check an algebraically distinct direct-product derivative, and sample the Rouche circle at 64 angles. The sampled circles are not continuum enclosures. No precision-critical conclusion rests on those samples.

The seven changed controls reject: removing the lower boundary, counting points instead of critical order, testing only one fixed strip, replacing eta^2 by eta^4, a wrong quadratic coefficient, bounding ordered pairs linearly by edges, and deleting contact uniform integrability.

## Interpretation and boundaries

The new result is an ordinary moving-cutoff derivation. Independent analytic review remains outstanding. No independent referee, kernel check, high-height zeta sample, finite prime enumeration, or verification of the upstream Xu arithmetic was performed. Full repository test suites were not run for this isolated derivation.

The strongest resulting count ceiling is 0.1436296658 under the mean_scale_transfer source inputs, or the exact classical expression in README.md without Xu. Neither is little-o. The necessary and sufficient remaining condition is S_T(C)=o(N) for every fixed C>0 in the actual moving quadratic strip, including its lower boundary. A fixed-C geometry claim and deletion of integrability are refuted by explicit finite-divisor controls, not by purported zeta counterexamples.

 Checks used one core and approximately 12 MiB RSS, well below the resource ceiling.
