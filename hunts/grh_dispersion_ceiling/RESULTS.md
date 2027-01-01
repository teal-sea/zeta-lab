# What a prime sum's phase can and cannot tell us

**Exploratory. The target 0.14 remains open. There is no new bound on the proportion of simple zeta zeros.** A repeated zero makes the zeta derivative vanish. The detector built from that derivative has a conditional lower bound of 7/8 for the simple fraction. Equality would force the detector to take just two values. An independent measurement of the imaginary part of a prime sum could rule that out.

## What the calculation says

Write $X=T/(2\pi)$ and $L=\log X$. At a zero $\rho$, form $Y=\sum_{p\le X^{9/10}}(\log p/L)p^{-\rho}$ over primes. Give each zero, counted with multiplicity, weight $w(\gamma/T)^2$ for a fixed nonzero real smooth $w$ supported compactly in $(1,2)$, normalized to sum to one. Write $E$ for this average. The key distinction is

$$E[(\operatorname{Im}Y)^2]=\tfrac12\left(E|Y|^2-\operatorname{Re}E[Y^2]\right).$$

- **What the short averages force.** Under RH, the short linear prime data give a limiting lower bound of $1/400$. A [matching covariance construction](fixed_phase/CALIBRATION.md) shows that the listed data alone cannot force more. That construction is not a zeta counterexample.
- **What would suffice.** At this fixed cutoff, a limiting lower bound of $7/50$ would give a conditional bound of $40209890000/45941817879>7/8$ using three additional detector moments. Those moments are not established at this length. The [calculation with a cutoff tending to one](phase_input/README.md) is a different conditional statement, not an extrapolation from this sample.
- **What is missing.** The [signed prime-product calculation](fixed_phase/README.md) gives a comparison of $959/6000$ minus half an unknown signed discrepancy, up to a vanishing remainder. Establishing $\limsup D_{\rm all}\le119/3000$ would suffice for the phase target. Evaluating the reference series does not bound that discrepancy. The [detector estimate](fixed_detector/REVIEW.md) handles a transition range of an auxiliary arithmetic sum, not its entire tail or its transfer to zeros.

## What was measured

For the [recorded scan](fixed_phase/scan.csv), the numerical weight is the endpoint-flat bump described in [the calibration note](fixed_phase/CALIBRATION.md#numerical-provenance). The scan covers 34,269 cached ordinates across disjoint windows. The two evaluation methods share the ordinates and cutoff. They check the arithmetic, not completeness or multiplicity.

| T | Ordinates in (T, 2T) | Mean squared magnitude | Real part of mean square | Mean squared imaginary part |
|---:|---:|---:|---:|---:|
| 1,875 | 1,815 | 0.34729815 | 0.02516003 | 0.16106906 |
| 3,750 | 4,045 | 0.35668922 | 0.03350775 | 0.16159074 |
| 7,500 | 8,918 | 0.36094554 | 0.04292548 | 0.15901003 |
| 15,000 | 19,491 | 0.36876739 | 0.04760934 | 0.16057902 |

**A warning about the apparent agreement.** In the highest window, the first two measurements fall about 0.0362 and 0.0377 below their respective comparison values $81/200$ and $32/375$. The deficits nearly cancel in the difference. The last column's proximity to 0.159833 is therefore not independent confirmation that the unknown term tends to zero.

## Checks and failed shortcuts

The proposed unsmoothed constant term fails at every odd jump. The calculation instead uses a smooth transform. A bound that treats the two signs separately with fixed unequal prices grows with height. In the detector sum, even the term with divisor one gives the wrong order of magnitude if only the zero frequency is kept. The reflection law, the odd jumps and the reversed Fourier phase check different failure modes. The arguments here are written derivations pending outside review. The scripts check selected identities and finite observations, not the limiting estimates. No novelty is claimed.

[Run log and replay commands](RUNS.md) · [Scope and stop conditions](MISSION.md)

## Separate multiplicity notes

[Four controls](multiplicity_controls/README.md) separate repeated zeros from three related questions about phases, matrix spectra and prime shifts. The two-width calculation assumes RH and reduces the contribution of well-separated pairs. Its energy bound remains open, as does the separate signed discrepancy estimate above.

## Contact-price result (30 December 2026)

The [reader overview](multiplicity_controls/CONTACT_OVERVIEW.md) gives the conditional ordered-contact and prime-energy ceiling 0.288128519585, its hypotheses, exact every-refit scalar separation, executable checks and limits. It is not a new proportion of simple zeros or an upstream proof.

## Signed derivative-moment top-conductor result (31 December 2026)

The [reader overview](signed_derivative/OVERVIEW.md) records the unconditional working analytic reduction of the top-conductor ($q \asymp T^{3/5}$) signed derivative-moment sum through divisor cutoff $d \le T^{11/20 - \varepsilon}$ on the full uncut arithmetic coefficients, the exact $D^4/(XY)$ sieve barrier at exponent $11/20$, the global norm obstruction, the common-rotation orthogonality identity for the prime-pair sum only, and the eight-height finite prime-pair experiment (5,832,526 eligible pairs). The derivation was AI-assisted. It is not a novelty claim, not a new proportion of simple zeros, and not a proof extending Bui and Heath-Brown's moment theorem.

## The doors

**Active constraints.** The first obstruction is the amount of phase information the linear averages contain. Their sharp abstract lower bound is $1/400$, so optimizing those same averages cannot reach $7/50$. The next constraint is cancellation in the signed difference between the prime weights near a product and the comparison series. Even solving that problem would leave the three long detector moments. The arithmetic transition estimate removes only one part of one moment.

**Frozen choices.** The prime cutoff is $9/10$ and the detector taper is $6(1-u^2)$. The weight $19/20$ in the Cauchy inequality gives an explicit sufficient bound, not an optimum. The cutoff $43/50$ for discarding the square of the largest primes reduces the largest product exponent from $9/5$ to $44/25$. Its cost is a tighter discrepancy allowance of $2131/375000$ on the retained region. Keeping the full square is also possible. The shift truncation exponent $1/100$ is a technical choice for the transform error.

**Information class.** Changing the cutoff and taper rearranges the existing data. Controlling the signed difference needs new information about primes near products of two primes. The first useful test is to retain both signs of each shift and compare their sum with the smooth reference by product size. A bound on absolute values separately cannot supply that cancellation. A finite comparison can reject a proposed error estimate at a stated height, but cannot establish it in the limit.

For the contact-price supplement, the [separate doors inventory](multiplicity_controls/CONTACT_OVERVIEW.md#the-doors) identifies the binding square/center-price intersection, its combining weights, frozen kernels and radii, and the extra arithmetic information still needed for a zero-density conclusion.

For the signed derivative-moment supplement, the [separate doors inventory](signed_derivative/OVERVIEW.md#the-doors) identifies the binding $D^4/(XY)$ barrier at $d = T^{11/20}$, the frozen length and taper choices, and the archimedean-arithmetic information needed on the remaining narrow tail $d > T^{11/20 - \varepsilon}$, which forces $r < q/Z \le Y/Z = T^{1/20 + \varepsilon}$. The exact condition is $r < q/Z$; $r < Y/Z$ does not imply the tail.
