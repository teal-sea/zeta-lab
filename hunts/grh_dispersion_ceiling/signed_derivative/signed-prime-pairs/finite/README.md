# Signed prime-pair arithmetic and unit rotation

The full signed sum changed sign three times across the eight heights and its normalized magnitude did not decrease monotonically. Six observed magnitudes were below one exhaustive rotation RMS; the two others were `1.242` and `1.092` RMS at `T=2048` and `16384`. This is a finite comparison, not a significance test or an estimate of limiting decay. Full even-conductor sums vanish exactly, but the divisor pieces do not.

| T | Eligible `(q,m)` | Signed S | S/(T L³) | Abs q | Abs `(q,m)` | Rotation RMS | S/RMS |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 512 | 2281 | 2.41050328 | 5.52519e-5 | 5.07872183 | 163.779707 | 3.30868929 | 0.7285372 |
| 1024 | 7831 | 0.135595864 | 1.00201292e-6 | 11.7748428 | 794.941784 | 12.3416934 | 0.01098681 |
| 2048 | 41247 | -21.2642866 | -5.35819511e-5 | 54.2349301 | 2997.50617 | 17.1276627 | -1.241517 |
| 3072 | 86359 | 1.84076732 | 2.52372065e-6 | 44.0739235 | 5566.0232 | 21.0956096 | 0.08725831 |
| 4096 | 163978 | 7.31039784 | 6.55961492e-6 | 86.3907745 | 9693.55731 | 30.861686 | 0.2368762 |
| 8192 | 708587 | 8.66506445 | 2.86597746e-6 | 160.506417 | 32085.4182 | 48.6966292 | 0.1779397 |
| 12288 | 1788381 | 8.73414505 | 1.63301131e-6 | 313.204676 | 77492.453 | 69.1027523 | 0.1263936 |
| 16384 | 3033862 | -85.967736 | -1.07801136e-5 | 471.037187 | 117992.747 | 78.7023647 | -1.092315 |

See [verify.stdout](verify.stdout) for all/odd/even band totals and band RMS at every height, support counts, sign counts and resource usage. At `T=16384`, the odd small, transition and large totals were `+3.21529748`, `+34.1966514`, and `-123.379685`; the even totals were `+6.79535342`, `+22.5175660`, and `-29.3129194`. The combined large bin drove the negative full result at that height. Neither bin RMS values nor their squares may simply be added to recover the full RMS: the bins share one multiplier at each `q`.

## Arithmetic and control

The evaluator uses `L=log(T/(2*pi))`, signed `b(q)`, the checked integer endpoints for `q,m` from the prior evaluator, and integer power comparisons for `p,s,d`. It enumerates distinct primes `p<s` with `T^.30<p<=T^.50`, `s>T^.65` and `gcd(ps,q)=1`, from a sieve through possible `s`, never through `m`. The moment with three positive prime-factor slots vanishes on `m=ps`. Of the two ordered `Lambda*log` terms, only `Lambda(p)log(s)` survives the standalone log cut, so the coefficient is `-L*log(p)*log(s)`. The restrictions removed no candidates by `s` cut or order at these eight heights, but they were checked and the cut changes a tiny fixture. This is not the earlier uncut `Omega(m)=2` total, which also included other factor ranges and prime squares.

For each pair the code sums `(cos(2*pi*m*inverse(r mod d)/d)-mu(d)/phi(d))/phi(r)` across `dr=q`, with the `d=1` term set to zero. It applies the outer weight `b(q)/q` and the coefficient. It also retains the three band sums using `d^10 <= T^3`, `T^3 < d^10 <= p^5*T^3`, and the remainder, with the actual `p`. The independent kernel oracle is the real part of `product_(f prime | q) [exp(2*pi*i*m*inverse(q/f mod f)/f)+1/(f-1)]`. CRT expansion recovers the uncentered divisor expression divided by `phi(q)`; the subtracted constants sum to `sum_(d|q) mu(d)/phi(q)=0`. For even `q` the factor at `f=2` is zero on units. All divisor-summed unit and pair values matched the independent product within `1.84e-15` absolute, and all divisor unit means were within `4.08e-16` of zero. Only after this check is the even full value stored as exact zero; no such adjustment is made to individual bands.

`Abs q` sums the absolute per-conductor totals; `Abs (q,m)` sums the absolute contributions after divisor projection at each pair. The two are triangle controls, whereas the RMS is a reference scale, not a bound for unrotated arithmetic. Signs in captures use `1e-12` absolute tolerance, with within-group conductor sign changes counted in increasing `q` after zeros are removed. Normalized columns use `T L³`; JSON also records the signed price `4*pi*(225/256)*S/(T L³)` when comparing on the earlier score scale.

The rotation control enumerates exactly every multiplier `u` in the unit group at each `q`. For each fixed pair, `m -> um mod q` is uniform on the same unit domain over this enumeration; each multiplier permutes the empirical residue histogram rather than preserving its labels. The same multiplier is used for all pairs and divisors at that `q`, and independent choices across `q` define the control variance as the sum of per-`q` centered variances. It uses no Monte Carlo. The reported exhaustive moments are binary64 evaluations, not symbolic or interval-enclosed values. `S/RMS` in the table is `(S - control_mean)/RMS`, with mean zero in exact arithmetic. The raw rotation arrays are in increasing unit order; `u=1` reproduces the observed projection. The raw per-`q` records also retain the unit histogram and SHA-256 of the eligible pair roster in increasing `p` then `s`, encoded as little-endian int64 pairs. No per-pair files are needed to recover the recorded per-pair absolute totals by replay.

## Checks and adverse controls

[controls.stdout](controls.stdout) records 147 independent tiny prime pairs at `T=32,64,128`, 12 conductors and 352 rotated sums against trial primality, literal standalone-cut coefficients and direct primitive Gauss sums. Maximum checked discrepancy was `5.78e-15`. The test also checks the original evaluator still rejects `4097` and exercises exact band boundaries and a divisor that changes bin as `p` changes. Adverse fixtures:

- At `(T,q,p,s)=(32,7,3,13)`, the actual signed contribution was `-0.0482488937`; the other Gauss convention gave `-0.00367002387`, and replacing `b` by `abs(b)` gave `+0.0482488937`.
- At `(512,35,7,419)`, omitting the unit restriction admitted a nonunit and changed the contribution from `0` to `-0.0758239788`.
- At `(32,6,5,7)`, the cut coefficient was `0`; the uncut coefficient was `-10.1963268`.


## Reproduction

From this directory (`signed-prime-pairs/finite/`), in a fresh replay directory with unused labels:

```bash
export PYTHON_BIN=/usr/bin/python3
run=../../derivative-gain/finite/run.sh
bash "$run" controls check_pairs.py
for t in 512 1024 2048 3072 4096 8192 12288 16384; do
    bash "$run" "t$t" prime_pairs.py "$t" || exit "$?"
done
bash "$run" verify verify_capture.py
```

To recheck the original capture bytes instead, run `sha256sum -c SHA256SUMS`, or independently recalculate statistics with `PYTHON_BIN=/usr/bin/python3 bash ../../derivative-gain/finite/run.sh verify-replay verify_capture.py`. The inherited launcher uses system Python `-B`, unsets `PYTHONPATH`, pins one core and numeric-library thread, and applies an 850 MiB address-space cap plus 97 s timeout with 2 s grace. The largest height used a sieve through `92500`, `4.322 s` in process and `42360 KiB` peak RSS. All checks run locally with system Python and NumPy.
