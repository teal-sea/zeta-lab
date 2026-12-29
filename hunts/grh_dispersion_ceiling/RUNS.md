# Run log and reproduction

The four analytic attempts below are retrospective records. Their start and end times are recorded in UTC. The artifacts column points to the surviving mathematics, not to an endorsement of the original derivations. The final block records a fresh replay of the finite checks. No fit to the four windows is used in the proof attempts.

## Replay

From the repository root, using the repository Python environment with NumPy installed:

```bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
P="$PWD/.venv/bin/python"
cd hunts/grh_dispersion_ceiling
sha256sum -c PHASE_SHA256SUMS
"$P" -IB fixed_phase/calibration.py | diff -u fixed_phase/calibration.log -
"$P" -IB fixed_phase/review_controls.py | diff -u fixed_phase/review_controls.log -
"$P" -IB phase_input/check.py | diff -u phase_input/verification.txt -
"$P" -IB fixed_phase/replay_scan.py | diff -u fixed_phase/scan.csv -
```

Only the scan needs NumPy. The archived CSV is printed to eight decimal places. The two trigonometric evaluations are compared before rounding. Small floating-point differences on another platform require investigation, not replacement of the original file. The raw input is the lab's own Riemann-Siegel scan cache (`zeta/statistics.py`, `zero_ordinates`, maximum height 30,000), included so that replay does not have to regenerate it. The scan is not an interval enclosure. The checks use assertions, so do not enable Python optimization.

```runmanifest
id: phase-first-pass
hunt: grh_dispersion_ceiling
started: 2026-12-29T01:18:09Z
finished: 2026-12-29T01:26:19Z
ran:
  - Weighted explicit-formula derivation and a sign check against the short cutoff
outcome: Timed out with a partial argument. Its unsmoothed constant-term step failed the odd-jump control.
artifacts:
  - hunts/grh_dispersion_ceiling/fixed_phase/README.md
```

```runmanifest
id: detector-first-pass
hunt: grh_dispersion_ceiling
started: 2026-12-29T01:18:10Z
finished: 2026-12-29T01:26:20Z
ran:
  - Attempted stationary-phase reduction for the long detector mean
outcome: Timed out without a uniform transfer error or a full estimate for the prime tail.
artifacts:
  - hunts/grh_dispersion_ceiling/fixed_detector/REVIEW.md
```

```runmanifest
id: smooth-comparison
hunt: grh_dispersion_ceiling
started: 2026-12-29T01:32:42Z
finished: 2026-12-29T01:36:12Z
ran:
  - Mellin inversion for the smooth prime-pair comparison
outcome: The comparison term is 32/375. The actual signed discrepancy is not bounded at the required scale.
artifacts:
  - hunts/grh_dispersion_ceiling/fixed_phase/README.md
```

```runmanifest
id: detector-poisson
hunt: grh_dispersion_ceiling
started: 2026-12-29T01:32:45Z
finished: 2026-12-29T01:35:26Z
ran:
  - Poisson transform in the cofactor and a check of the isolated zero frequency
outcome: The zero frequency alone gives the wrong order for divisor one. Subsequent analysis bounds one transition range only.
artifacts:
  - hunts/grh_dispersion_ceiling/fixed_detector/REVIEW.md
```

```runmanifest
id: fixed-cutoff-replay
hunt: grh_dispersion_ceiling
started: 2026-12-29T14:01:36Z
finished: 2026-12-29T14:01:38Z
ran:
  - .venv/bin/python -IB hunts/grh_dispersion_ceiling/fixed_phase/calibration.py
  - .venv/bin/python -IB hunts/grh_dispersion_ceiling/fixed_phase/review_controls.py
  - .venv/bin/python -IB hunts/grh_dispersion_ceiling/fixed_phase/replay_scan.py
  - .venv/bin/python -IB hunts/grh_dispersion_ceiling/phase_input/check.py
outcome: All four outputs matched the retained files on Python 3.11 with NumPy 2.4.6. No asymptotic inference.
artifacts:
  - hunts/grh_dispersion_ceiling/fixed_phase/scan.csv
  - hunts/grh_dispersion_ceiling/fixed_phase/zeros_rs_scan_T30000.npz
  - hunts/grh_dispersion_ceiling/fixed_phase/calibration.log
  - hunts/grh_dispersion_ceiling/fixed_phase/review_controls.log
  - hunts/grh_dispersion_ceiling/phase_input/verification.txt
```
