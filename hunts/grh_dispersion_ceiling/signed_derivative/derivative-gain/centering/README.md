# Centering the top-conductor diagnostic

The large opposite-signed raw divisor totals mostly reflect an exact constant-mode offset. At `T=4096` their uncentered values were `−14148.67409` and `+14165.21198`. Removing that mode leaves **`+4.94814` and `+11.58976`**, which reinforce rather than cancel. The full signed result is unchanged.

## Identities and checks

For squarefree `q>1`, reduction from units modulo `q` onto units modulo `d|q` has equal fibers. Multiplication by the inverse of `q/d` permutes unit classes modulo `d`. Therefore the mean over units of the `d` summand, including its `phi(d)` multiplier, is the Ramanujan sum `mu(d)` (including `d=1`). Since `sum_(d|q) mu(d)=0`, the proper terms have total mean `−mu(q)`. Define

`B_q = mu(q) b(q)/(q*phi(q)) * sum_(m in the original window, gcd(m,q)=1) [c*a2(m)−L*a1(m)]`.

The raw top piece is the centered top piece plus `B_q`. The raw proper piece is the centered proper piece minus `B_q`. Their sum is invariant for every `(q,m)`, not merely on average; the arithmetic size of `B_q` and the centered pieces is measured. For even squarefree `q`, the full primitive kernel vanishes pointwise: the factor at `2` is `1+exp(pi*i*odd)=0`. The even centered pieces remain exact opposites, regardless of the window. Thus the full signed total equals the odd-only total, an identity. None of these identities makes the odd centered sum small.

Complete residue enumeration checked 618 divisor means over 8,624 conductor-times-unit residue classes across the seven heights, as well as the production top, proper and full means. Maximum absolute discrepancy was `6.66e−15`, with check tolerance `1e−10` absolute or `1e−12` relative. The original six height results use the saved per-conductor totals and windows; only the offset and new sub-sum diagnostics were computed. The off-grid height uses the original evaluator in place.

## Measured totals

Here the offset is `sum B_q`. The last two columns partition the same full signed sum by the number of prime factors of `m`, counted with multiplicity; they do not split the conductors. The `m` with `Omega(m)=2` include prime squares. On that set `a2=0` identically because a nonzero convolution term needs at least three prime factors from `Lambda`, `log`, and `log`, even when `k=1`. All such coefficient entries in the computed arrays were also checked for exact zero.

| T | Offset | Centered top | Centered proper | S / (T L³) | S, Omega(m)=2 | S, rest |
|---:|---:|---:|---:|---:|---:|---:|
| 128 | −79.08312205 | −6.391852025 | 0.1503660096 | −0.001780664359 | −4.335054889 | −1.906431127 |
| 256 | −259.574617 | 12.21259576 | 1.987431037 | 0.001088618906 | 5.761955754 | 8.438071044 |
| 512 | −653.8935391 | −8.688293619 | 3.722809218 | −0.0001138154217 | −0.4704972867 | −4.494987115 |
| 1024 | −2137.120056 | 7.301076581 | 5.931732615 | 0.00009778650605 | −38.43947150 | 51.67228070 |
| 2048 | −5128.370410 | −0.0223208887 | −12.14215028 | −0.00003065214982 | 57.46738218 | −69.63185335 |
| 3072 | −9960.790132 | −14.99938552 | −10.99539799 | −0.00003563925275 | −85.89637518 | 59.90159167 |
| 4096 | −14153.62223 | 4.948135723 | 11.58975583 | 0.00001483943863 | −36.90059685 | 53.43848840 |

At `T=4096`, the odd-only offset was `−9744.42172` and the odd centered pieces were `+8.15723` and `+8.38066`. The even offset was `−4409.200508` and the even centered pieces were `−3.20909` and `+3.20909`. The full parity breakdown for every height is in [table.stdout](table.stdout). The `Omega(m)=2` group and its complement often oppose after summation; at `T=4096` they were `−36.90060` and `+53.43849`. That opposition is measured, not an identity. There were zero meaningfully opposing `m` inputs at all seven heights, either counting distinct `m` or `(q,m)` pairs, including before the coprimality filter. The criterion requires opposite signs for `x=c*a2` and `y=−L*a1` and `min(abs(x),abs(y)) > 1e−10 + 1e−12*max(abs(x),abs(y))`. This is a finite coefficient check, not a general sign theorem.

The off-grid `T=3072` result was `S=−25.99478351`, with normalized magnitude `3.56393e−5`, larger than the `3.06521e−5` at `T=2048`. Its sign is also negative, so both the sampled monotone decline in normalized magnitude and the adjacent sign alternation fail on insertion of `3072`. This is not an asymptotic test or a bound on the full moment.

## Replay

Run in this directory (or an empty sibling with the script copied in), using unused capture labels:

```bash
for t in 128 256 512 1024 2048 3072 4096; do
    bash ../finite/run.sh "t$t" center.py "$t" || exit "$?"
done
bash ../finite/run.sh table center.py --table
```

Each height was run sequentially under the frozen launcher with `-B`, one pinned CPU, the 850 MiB address-space cap and the 97-second timeout with 2-second grace. The longest recorded process took `0.938` s; largest recorded peak RSS was `42452` KiB. Per-conductor JSON lines, summaries, stdout tables, stderr captures and launch receipts are retained here. The original `finite/` evidence was used read-only. `sha256sum -c SHA256SUMS` verifies this supplement.
