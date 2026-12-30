# Execution record


## Executed

* Read bridge (5)-(10), Xu Sections 4, 6, 7 and Appendix A, and the specified
  ancillary members as data. Verified supplied archive SHA256.
* `python3 -IB .../joint_merger_cost/check_joint.py`: exit 0. Captured raw stdout
  in `checks.json`. Exact rational checks cover 10,000 integer sizes, both
  optimal scalar populations, and two rejected adverse controls. The changed
  lambda=1/2 population genuinely satisfies both budgets and beats the claimed
  bound for the real lambda, so changing the input matters.
* A timed stdlib subprocess replay exited 0 with empty stderr, measured elapsed
  0.6602344169950811 seconds and maximum resident set 18700 KiB. Raw metrics
  are in `resources.json`. Single sequential child; no parallel work.
* Optional the optional external timing utility was unavailable.  The
  actual successful resource measurement used stdlib `resource` and
  `time.monotonic` instead.

## Verification boundaries

The rational scalar derivation is checked by exact arithmetic and backed by
an explicit all-integer factorization, not a floating optimizer. Archive
source text was inspected to establish multiplier order, sign, lifting, and
normalization. Downloaded Python code was not executed. The full upstream
moment integrals, rational PSD dual and residual majorant were not independently
recomputed. The published truncated Theorem 1 value is taken as input.

The shrinking-positive-gap transfer, its sign slack and weight removal remain
analytic assumptions specified as H, S, W in README.md. For the strongest
ceiling only H and W are needed. S is needed for the square-blend comparison.
No external referee, Lean build or kernel proof was run.
