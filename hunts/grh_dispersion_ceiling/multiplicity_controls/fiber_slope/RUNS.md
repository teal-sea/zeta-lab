# Execution record

Initial instrumentation attempt failed before executing the diagnostic: the optional external timing utility is absent, exit 127.  Replaced it with stdlib subprocess, resource and monotonic timing.

Final run used `python3 -IB check_fibers.py` from the repository root with its scoped path, subprocess timeout 90 seconds, RLIMIT_AS 550 MiB, and affinity pinned to one available core. OPENBLAS_NUM_THREADS and OMP_NUM_THREADS were both 1.

Raw stdout is checks.json, unchanged. Final receipt:

```json
{"exit_code": 0, "elapsed_seconds": 7.125, "maxrss_kib": 16804}
```

An earlier successful diagnostic before adding the positive-pair-measure checks returned exit 0, elapsed 6.489 seconds, max RSS 16748 KiB. No numerical claim is an interval enclosure. The ordinary proofs have no independent review.
