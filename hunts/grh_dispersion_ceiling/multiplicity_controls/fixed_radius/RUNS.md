# Execution and limits

Owned path: `hunts/grh_dispersion_ceiling/multiplicity_controls/fixed_radius/` only.

## Completed execution

On 2026-12-30 UTC, Python 3.13.5, one affinity-pinned core (CPU 0), 550 MiB address-space cap and 30 second timeout:

```sh
set -euo pipefail
ulimit -v 563200
timeout 30s taskset -c 0 python3 -IB -c "import runpy,time,resource,sys; start=time.monotonic(); runpy.run_path('hunts/grh_dispersion_ceiling/multiplicity_controls/fixed_radius/check_fixed_radius.py',run_name='__main__'); print('elapsed_seconds=%.6f max_rss_kib=%d' % (time.monotonic()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),file=sys.stderr)" | tee hunts/grh_dispersion_ceiling/multiplicity_controls/fixed_radius/checks.json
```

Exit 0. Measured elapsed 0.058097 seconds, maximum RSS 13420 KiB. `checks.json` is actual stdout, not synthesized data. `git diff --check` passed.

- 12 rational two-site/mass cases, with exact derivative numerator identities at four rational separations.
- An exact escaping-component adverse case: total critical order 13, near-gap budget 12, radius 1/100000, top boundary value 6103515625/1962637152460137 below that radius. The path from the interior critical point to the top is contained in the sublevel. Dropping the bad-potential term fails.
- Remote-label deletion is rejected by a positive exact rational potential contribution.
- 601 cell centers in a finite convolution control: sum P^2 = 3542.4841374145285, compared with the rigorous-envelope RHS 46625 for that finite occupancy vector. Four bad-tail thresholds checked.
- 901 reference-point positivity/disk-grid checks; 808 local rectangle boundary samples.
- Direct midpoint quadrature of the classical cosine witness gives J=1.3274992377410302 versus the analytic expression's floating value 1.3274992963205885. The resulting ceiling expression evaluates to 0.16374964816029425. These decimals are not interval enclosures.
- Four explicit radius-parameter choices satisfy the fixed-radius guard.
- Two intentional false assertions were rejected, not counted as production failures.

An optional timing invocation first failed because the optional external timing utility is absent. It did not execute the checker and temporarily left the stdout file empty through `tee`. The stdlib `time` and `resource` wrapper above replaced it and regenerated the complete stdout. No dependency was installed. Two earlier direct checker runs had already exited 0; the recorded wrapper run includes the final exact derivative identity checks. A subsequent direct replay matched `checks.json` byte for byte.


## Analytic evidence and remaining limits

The README is an ordinary proof, not independent review or kernel verification. The checker validates exact fixtures and samples finite estimates; it does not verify Montgomery's theorem, RH, the infinite-product estimates or the high-height limit computationally. No actual zeta zero tables or Xi values were evaluated.

The main proof has an explicit local-potential cost 51456/K, not an unexplained little-o. That cost becomes negligible as the target radius tends to zero AFTER height. The remaining height-first near-gap loss is C0. Its established restricted-Montgomery ceiling is the exact trigonometric expression in README Section 6, not zero. Xu's 0.1436296658 is only an optional conditional corollary if the separate mean-scale transfer controls this same C0; a shrinking-cutoff result alone does not suffice.

During self-review the retained zero window was enlarged to [T-2,2T+2]. This is needed because alpha may be as low as T-1 and beta as high as 2T+1; the extra unit of padding makes the remote-tail lower distance uniform. This was corrected before the saved evidence run.

 Independent analytic review remains outstanding.
