# Four simple roots or two simple roots and a double?

**The same pair data permit both, even if every root is real.** A three-point average tells these two trigonometric examples apart. They are periodic functions, not L-functions, and the ambiguity is not a statement about zeta.

## Use the same family as the lab

Write t = u/4. The period in u is 8π. Set

    Yα(u) = 2 cos(2t) + 2 cos(t+α) + 1.

Compare α = 0 with the acute angle α★ having cosine c = (5√15 − 2√6)/18. These settings have identical Fourier magnitudes and identical top coefficients at frequencies ±1/2. For every lag, translation averaging the product of two copies leaves only opposite frequencies. Their phases cancel. The same holds for all the lab's translation-averaged quadratic correlations of fixed derivatives and complex translates. In particular supplying the correct zero-location constraint to this family still does not determine the simple count.

| Per period | α = 0 | α = α★ |
|---|---:|---:|
| Total roots counting repetitions | 4 | 4 |
| Distinct sites | 4 | 3 |
| Simple roots | 4 | 2 |
| Nonreal roots | 0 | 0 |
| Three-point mean below | 3 | (106 − 20√10)/27 |

## Root calculation

With z = exp(it), multiply by z². At zero phase this gives `(z⁵−1)/(z−1)`, so the four nontrivial fifth roots of unity are simple. In the second case the zero condition at x = cos t is

    2x² + cx − 1/2 = sin(t) sin(α★).

Squaring and substituting X = 6x gives the following factorization of 972 times the difference of the squares:

    (X − X₀)² Q(X),  X₀ = √6 − √15,
    Q(X) = 3X² + (4√6 − √15)X − 12(1+√10).

Both Q(−6) and Q(6) are positive while Q(0) is negative. For example, 0 < 4√6 − √15 < 7 and 12(1+√10) < 60 suffice. Q(X₀) = 45(2 − √10) ≠ 0. Thus the three distinct X values lie strictly between −6 and 6. At each, the unsquared equation fixes the sign of sin t uniquely, so no extraneous root is included. The other factor from squaring is nonzero and the coordinate change has nonzero derivative. Hence the multiplicities are exactly 2,1,1. These exhaust the quartic in z; all solutions have |z| = 1. Neither example has an endpoint zero. The count uses the unsquared equation at each bracket, not a rotation integral.

## The observation that distinguishes them

Average `Y(u) Y(u+s) Y(u+2s)` independently over u and s on a period. Frequencies in quarter units must obey `j+k+l=0` and `k+2l=0`. Only `(0,0,0)`, `(1,−2,1)`, `(−1,2,−1)` survive. This gives `1+2 cos(2α)`, a phase that a pair cannot see. The experiment identifies a missing observable; it does not turn it into a uniform detector of collisions. Simple roots approaching a collision can have cubic averages arbitrarily close to the collision value. For example, for α just below α★ the double minimum splits: the second derivative in t of Y/2 is √10 and its derivative in α is −sin(t+α★) > 0 there. The other two simple roots persist.

What remains unresolved is a bound uniform enough to constrain a population in growing height windows. This note does not supply that bound, and it does not locate zeros of zeta.

Run `python3 -IB check_real_rotation_control.py` (SymPy) for the factorization, the sign checks used as root brackets, and the frequency enumeration. `checks.log` records its output. `example.py` is an auxiliary rational check that the stated polynomial identity holds in Q(√2, √3, √5). It is not a proof of the root brackets: comments that treated integer comparisons as locations of cosine roots were misleading, and the multiplicity count is the argument above. The calculation uses neither a minimality assertion nor a classification of all phases.