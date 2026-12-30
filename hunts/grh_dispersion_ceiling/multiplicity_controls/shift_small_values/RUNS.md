# Execution and evidence record

- Owned path only: `hunts/grh_dispersion_ceiling/multiplicity_controls/shift_small_values/`.
- BFH input SHA256: `076ba96e2173f9e42052bff6da68a05b62fd837819836c38ced40d2a44344cb1`.
- Neighbor bridge README SHA256: `26cc02d0c14e2829fc061d133fe28fb2a955be65dd3f811323a3cde110b771e1`.

## Executed

1. Ran python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/shift_small_values/check_shift.py`, capturing unmodified stdout in `checks.json`. Exit 0.
2. Replayed the same script using a subprocess wrapper and required exact stdout equality to `checks.json`. Output:

       replay_stdout_identical=True elapsed_seconds=0.374 maxrss_kb=11964


Controls: three configurations, with 4, 7, and 5 labels, sampled at 12001 points each. The 5-label simple control has no bad labels. Nine midpoint integrals use 10000 nodes each. The exact rational arithmetic gives k=15/32, D=225/256, and scale gain 1/2. Two exponent-direction assertions and one adverse capped-occupancy rejection passed. These are execution counts, not counts of proved zeta cases. The quadrature is not enclosed.

## Failure and caveats

A timing-only replay attempted the optional external timing utility, which was unavailable in the original run. That wrapper failed with exit 127 before running Python. The replacement stdlib `time.monotonic` and `resource.getrusage` subprocess wrapper succeeded and reproduced the saved stdout exactly.

The main analytic result is a sufficient ratio-moment theorem with a full overlap payment. The required arithmetic input remains unproved. The BFH comparison is a checked exponent derivation from its stated bounds, not a computed zeta moment. There was no independent reviewer or proof-kernel execution.
