# Execution and limits

Owned path: hunts/grh_dispersion_ceiling/multiplicity_controls/cluster_transfer/.

## Executed

- `python -IB .../check_transfer.py`, exit 0. Captured stdout is checks.json.
- 1000 exact rational multiplicity-price controls passed, covering m=2 through m=1001.
- Positive gap Taylor fixture passed at h=10^-30. Its derivative is nonzero, but has the required smallness.
- Strengthened Proposition 6.3(iii) sign and bonus passed, with exact bonus 1/2.
- Three adverse assertions rejected: false exact derivative vanishing, false uniform absolute error after expanding a growing-m square, and an insufficient linear price at t=1/4.
- Exact unit-count surrogate rejects the proposed 101-label chain under occupancy cap 100.
- Python 3.14.9. Bounded replay measured 0.09428854900033912 seconds and child max RSS 14384 KiB, exit 0. This is measured process execution, not a certificate of the analytic proof.
- Captured output initially omitted its final newline because the terminal tool trims it. The newline was restored to checks.json. The normalized replay was otherwise identical, 621 process stdout bytes versus 620 initially captured bytes.

- Source TeX member SHA256: ec98b33f7804855e50a1399b5dc175538f4bc13b05b77489d50388b9d3d6e7ec, read directly from the user-provided tgz with tarfile.extractfile.

## Execution issues

the optional external timing utility is absent. Its first attempted timing command did not run the test. A stdlib subprocess/time/resource wrapper replaced it;  The first strict stdout replay comparison failed only because of the captured final newline, diagnosed and corrected as above. The test itself returned 0 throughout.

## Evidence boundaries and remaining input

The written proof is an ordinary analytic derivation, not independently reviewed or kernel checked. Finite controls are exact stdlib arithmetic, not actual Xi data or enclosures. Source identities and the evaluated rational dual data from Xu are explicitly assumed, not independently recomputed. The new mixed moments and endpoint constants therefore remain source-conditional inputs. The evaluated rational dual must supply the actual multiplier lambda for the lower inequality of Proposition 6.3(iii); its sign and normalization are retained symbolically here. No Section 7 packing improvement is claimed for the tiny-gap blocks.
