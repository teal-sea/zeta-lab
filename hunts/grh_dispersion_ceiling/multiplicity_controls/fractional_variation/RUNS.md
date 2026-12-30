# Local execution and limits


The finite diagnostic uses Python with only the standard library.

Three executions were made: initial baseline passed; after adding the sharper explicit endpoint allowance, the unchanged four parameter cases passed again; the final pass also checked the averaged cutoff inequality using an elementary finite-product integral. The final execution stdout is `checks.log`. No failing mathematical checks occurred. No actual zeta integral was computed. The reported Decimal values are not outward-rounded bounds.

The changed case has h=3/7, p=1/1000000, a positive gap 1e-40, and a triple root. Its tiny-gap weight is approximately 0.9998157262323185. It has N=7, D=5, repeated-label fraction 3/7, and the explicit variation inequality bounds that fraction by approximately 0.5714827962389126. Its full peak-partition half variation is approximately 4.9998111910832171, whereas a uniform 1000-panel partition sees only 0.0000410542702864. A fine-looking uniform grid is not a completeness check.

The separate zero-internal-site case exercises the whole-interval edge bound; the endpoint-root case excludes those endpoints from label and site counts. Exact rational polynomial differentiation checks both derivative formulas at three non-root rational arguments per case.

```runmanifest
id: fractional-variation-20261230-local
hunt: grh_dispersion_ceiling
started: 2026-12-30T01:11:54Z
finished: 2026-12-30T01:18:14Z
ran:
  - timeout 45s python3 -I -B hunts/grh_dispersion_ceiling/multiplicity_controls/fractional_variation/check_fractional_variation.py
outcome: Four finite-product cases passed exact derivative and Decimal variation checks; the required asymptotic zeta lower bound remains unproved.
artifacts:
  - README.md
  - check_fractional_variation.py
  - checks.log
```
