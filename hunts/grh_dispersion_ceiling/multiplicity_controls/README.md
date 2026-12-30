# Multiplicity controls

How do we distinguish one double zero from two nearby simple zeros? At a separation of ten base widths, combining two measurements cuts the normalized overlap from 3.85% to 0.143%. At a tenth of a width the overlap is still 99.6%. These are kernel values, not percentages of simple zeta zeros. The four notes below test distinct parts of the problem.

| Directory | What it is | What it is not |
|---|---|---|
| [two_widths](two_widths/README.md) | Conditional calculation under RH. SymPy checks of an overlap. One mpmath spot check at a single height. | A proof that the energy is at most the zero count. The missing inequality is Θ_U ≤ N + o(N). |
| [real_rotation_control](real_rotation_control/README.md) | Two trigonometric examples with the same pair data and different simple counts. | A statement about zeta. The three-point average distinguishes these two functions only. |
| [repeated_spectra](repeated_spectra/README.md) | One finite matrix group in which every element has a repeated eigenvalue, including the spectrum 1, 1, −1, −1, while the mean squared trace is 1. | A transfer to an L-function. A fourth-moment restriction that would exclude the example is not assumed. |
| [even_cell](even_cell/README.md) | One exact finite cell inside the paired sum of [the fixed-phase note](../fixed_phase/README.md), section 1. | A bound of 119/3000 on the signed discrepancy, and not the phase detector. |

## Replay

From this directory, with Python 3, SymPy and mpmath:

```sh
set -e
python3 -IB two_widths/check_two_widths.py
python3 -IB two_widths/spot_check.py
python3 -IB real_rotation_control/check_real_rotation_control.py
python3 -IB real_rotation_control/example.py
python3 -IB repeated_spectra/check_repeated_spectra.py
python3 -IB repeated_spectra/example.py
python3 -IB even_cell/check_even_cell.py
```

`example.py` under `real_rotation_control` checks a polynomial identity only. Captured output of the SymPy scripts is in each `checks.log`. `two_widths/spot_check.log` and `repeated_spectra/example.log` record the other two runs. Compare by running the script and reading the log. A numerical spot check is not an enclosure.

## What remains unresolved

The energy bound that would turn the two-width localization into a density statement. A uniform constraint on simple counts in growing height windows. Any passage from the finite matrix spectrum, or from one prime-pair cell, to zeros of zeta.

## Contact-price result (30 December 2026)

The [reader overview](CONTACT_OVERVIEW.md) gives the conditional ordered-contact and prime-energy ceiling 0.288128519585, its hypotheses, exact every-refit scalar separation, executable checks and limits. It is not a new proportion of simple zeros or an upstream proof.
