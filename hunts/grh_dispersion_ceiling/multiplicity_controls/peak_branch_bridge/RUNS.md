# Bounded execution record

Estimate before execution: six reduced polynomials of degree at most eight, 5000-iteration internal root-solve ceiling, 100-step bisection per gap and 90 factor-grid points. Expected under five seconds, one core, far below 600 MB.

```runmanifest
command: python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/peak_branch_bridge/check_bridge.py
output: checks.json
scope: exact rational identities and floating finite scouts, not Xi numerics
```

First execution returned exit 1 on an incorrect exploratory degenerate fixture: three equally weighted sites at 0,+sqrt(3),-sqrt(3) were wrongly expected to give 3(z^2+2)^2. Exact addition instead gives 3z^4+6z^2+24. The exact assertion rejected this fixture before any positive report. This was an input-identity failure, not a counterexample to the sorted comparison. Replacement: masses 5,1,5 at 0,+sqrt(44/5),-sqrt(44/5), with the outer sites carrying mass 5, gives the exact reduced polynomial 11(z^2+21/5)^2. The corrected run returned exit 0. No rejected mathematical premise was used in README.md.

A timing wrapper attempt failed because the optional external timing utility is absent. It did not execute the checker; its redirected output was regenerated immediately by the successful shell-builtin time replay. The final replay returned exit 0 and includes three local-constant substitutions and rechecks the higher-order example against both sorted entries. It retains two intentionally false assertions as caught negative controls. Six finite cases include simultaneous moduli.
