# Two widths for the simple-zero problem

**Conditional calculation, assuming RH.** This combines the weighted prime expression in [PRIME_INPUT.md](PRIME_INPUT.md) with the completed-product formula already used in Zeta Lab. No assertion that this is a new result in the literature. No proof of a new positive proportion.

## What the measurement bounds

Let I=(T,2T]. Count distinct zero heights y with multiplicity m_y. Put N=∑_I m_y and D=∑_I m_y². A site with m≥2 contributes m≤m(m−1) labels. Thus the number of nonsimple labels is at most D−N. The observations below take no list of zero heights as input.

Write S_b(t) = Re (ξ′/ξ)(1/2+b+it). Hypothesis: RH. Under that hypothesis, pairing the opposite ordinates in the completed product gives S_b(t)=∑_y m_y P_b(t−y), with P_b(v)=b/(b²+v²), over all ordinates. The completion terms belong inside S. The identity is used as stated here. No estimate about the speed of convergence of a fixed-frequency mean is needed, and none is assumed.

For a>0, form Q(t)=2S_a(t)−S_{2a}(t). Each site contributes a nonnegative peak m_y J_a(t−y), where

    J_a(v) = 2P_a(v) − P_{2a}(v) = 6a³/[(v²+a²)(v²+4a²)].

For R≥2 take W=[T−Ra,2T+Ra] and define

    E = ∫_ℝ J_a² = 11π/(12a),       Θ = (1/E) ∫_W Q(t)² dt,
    δ_R = 864/(77π R⁷).

Then **D ≤ Θ/(1−δ_R)**. Indeed all products are nonnegative, so we may keep just the self-products of sites in I. The interval [y−Ra,y+Ra] lies inside W for each. The two tails together cost at most 2∫_{Ra}^∞ 36a⁶/v⁸ dv = 72/(7aR⁷), giving the stated relative error. No minimum gap is required. The extra sites in the margins do not invalidate this upper bound.

## Why two widths help

The convolution identity ∫ P_b(t)P_c(t−v)dt = π P_{b+c}(v) follows by Fourier transformation, since the transform in angular frequency is π exp(−b|ω|). Thus ∫ J_a(t)J_a(t−v)dt = π(4P_{2a}−4P_{3a}+P_{4a})(v). At v=0 this gives E. Divide by E, set x=v/a and let H(x)=11(x²+4)(x²+9)(x²+16). The normalized overlap and its comparison with a single measurement at width a are

    r(x) = 144(x²+44)/H(x),
    4/(x²+4) − r(x) = 4x²(11x²+239)/H(x).

The second expression is positive for every nonzero gap. The comparison is for normalized full-line pairs at the same base width, not a theorem that every finite interval bound or every noisy measurement improves. Two isolated simple peaks together have energy 2+2r(x), tending to 4 as x tends to zero. A double peak gives 4 exactly. At x=10 the overlap falls from 1/26 to 648/452023. At x=0.1 it is still about 0.996.

## What can be removed from the arithmetic target

Take L=log T, a=2π/L², R=L and Δ=Ra=2π/L. Let Θ_U use the **finite** prime expression of [PRIME_INPUT.md](PRIME_INPUT.md) with U=6L/a. Combining the overlap estimate with the boundary and cutoff bounds gives, as T grows,

    Θ_U = D + ∑_{y,z in I, 0<|y−z|<Δ} m_y m_z r((y−z)/a) + O(N/L³).      (1)

The sum uses ordered pairs of distinct sites. Here are the details so the error is not an implicit spacing assumption.

1. **Separated pairs.** Riemann–von Mangoldt with logarithmic error gives N of order TL and O(L) labels per unit interval in [T−2,2T+2]. For a fixed label, distances from Δ to 1 contribute O(L·L⁻⁴), since r(x)=O(x⁻⁴) there. Distances from n to n+1, n≥1, cost O(L a⁴/n⁴) per shell. Counting both signs and then N labels gives O(N/L³) for all separated pairs in I, compared to the O(N/L) bound from this argument at a single width. No upper estimate for the close pairs was used here.
2. **Loss at the edges.** For the in-band sum Q_I alone the full normalized energy is O(NL): each label has O(L) neighbors within distance 1, and the rest were just bounded. Restricting to W loses at most δ_R per ordered near pair including coincident labels, by Cauchy and the two single-peak tail bounds. This costs O(NL/R⁷); any separated loss is already covered by step 1.
3. **Sites outside I.** Use the norm ‖f‖²=E⁻¹∫_W |f|². The O(L) outside labels within distance 1 of I contribute norm O(L) by the triangle inequality. Farther outside, W is within Δ<1/2 of I for large T. Each shell at distance n to n+1 from I has O(log(2+T+n)) labels, so the outside sum there is bounded in total pointwise by O(a³ L) using ∑ log(2+T+n)/n⁴=O(L). Its norm is O(√(aT) a³ L). Hence the squared-norm change is at most O(√(NL) B+B²) where B=L+√(aT) a³ L, which is o(N/L³).
4. **Finite prime cutoff.** The additional norm error is O(√(aT) T⁻² L⁸) by the prime-input note. Multiplying it by the sum of the two norms, O(√(NL)), still gives o(N/L³). This proves (1) with the indicated inputs.

The missing arithmetic inequality is **Θ_U ≤ N + o(N)**. This would suffice for density one. By (1) it also requires suppressing weighted close pairs of distinct sites, which is stronger than merely counting true repeats. The cutoff estimate does not furnish that inequality. Treat (1) as localization of the obstacle, not its solution. The prime expression is extremely long and inversion is poorly conditioned at large heights.

## Checks and boundaries of the evidence

`python3 -IB check_two_widths.py` (SymPy) checks the energy, overlap identities, sign comparison and width control. Output: `checks.log`. `python3 -IB spot_check.py` (mpmath, optional) uses ξ′/ξ directly at both widths without supplying any zero locations. For T=14, a=0.1, R=4, the normalized integral was 3.000002905 and 3.000003012 on two grids, or 3.000657151 with the tail allowance on the finer grid; the independent reference count is 3. This is a numerical sanity check, not an enclosure. These widths illustrate the finite bound, not the asymptotic schedule. The calculation did not enumerate prime powers to exp(U), infer an error bar from the grids, or estimate a population fraction.
