# A transverse exclusion for near-saturating double contacts

## Outcome

Under RH and the restricted pair formula, a derivative direction gives a new quantitative population constraint. It does **not** prove little-o of all double contacts. For the fixed kernel below, at most

    242/1875 = 0.1290666666...

of all zero labels can simultaneously have a partner at distance at most any fixed multiple of `2pi/log^2 T`, kernel sum `A <= 2.01`, and normalized transverse derivative `|B| >= 0.05`, in the height limit. The same bound holds for genuine repeats. A quarter-population with these marks is excluded even though a positive joint law matches the actual first and second moments of `(A,B)`, and its count-only projection passes the neighboring scalar population budgets. No assumption of independence of the marks is made in this exclusion.

This is an ordinary analytic derivation and an exact rational diagnostic, not independent review or kernel verification. It excludes a concrete class of remaining populations, not every positive density. It is not a full positive-law obstruction or a feasibility result for the continuum constraints and all Xu moments.

## 1. Frame and pointwise proof

Put `ell=log(T/(2pi))`, and use normalized lag `d_ij=(gamma_j-gamma_i)ell/(2pi)`. All sums below retain all zero labels, including multiplicity and ordinates outside the dyadic window. Fix

    psi=2/5, G(x)=sin(pi psi x)/(pi psi x), H(x)=G'(x)/(2pi),
    A_i=sum_j G(d_ij)^2,
    B_i=sum_j G(d_ij) H(d_ij),
    C_i=sum_j H(d_ij)^2.

Thus `D_i(x)=sum_j G(x+d_ij)^2` has `D_i(0)=A_i` and `D_i'(0)=4pi B_i`. The functions are real on the line. Their sums converge absolutely, and they are Gram entries of the same two functions on the same labels, not separately selected witnesses.

At an exact double label delete the self label and one partner at lag zero. Their joint Gram contribution is `diag(2,0)`, since `G(0)=1, H(0)=0`. Positivity of the residual Gram matrix gives

    B_i^2 <= (A_i-2) C_i.                                  (1)

This is strictly stronger than the all-label inequality `B_i^2 <= (A_i-1)C_i`. It prices a direction that a bound on `A_i` alone never sees. For a multiplicity `r`, deletion of all coincident labels gives `B_i^2 <= (A_i-r)C_i`. The pointwise statement uses neighboring labels, not a local-density surrogate.

For a distinct partner at lag `d`, delete self and that partner. Write

    alpha(eta)=sup_{|d|<=eta} |1-G(d)^2| = O(eta^2),
    beta(eta)=sup_{|d|<=eta} |G(d)H(d)| = O(eta).

Residual positivity and `C_i-H(d)^2 <= C_i` give

    (|B_i|-beta(eta))_+^2 <= (A_i-2+alpha(eta)) C_i.        (2)

The right side is nonnegative by the same residual positivity. Uniformity here comes from the fixed explicit functions on a compact lag interval, not differentiation of a nonuniform error term. In particular, if physical gaps are at most `2pi Q/log^2 T` for any fixed `Q`, then `eta=Q ell/log^2 T ->0`. There is no occupancy restriction and no deletion of a high-cost endpoint collar.

## 2. The arithmetic cost of the new derivative-square direction

Use Fourier convention `fhat(u)=integral f(x)exp(-2pi i ux)dx`. On `0<=u<=psi`,

    k(u)=Fourier(G^2)(u)=(psi-u)/psi^2,
    Fourier(GH)(u)=i u k(u)/2,
    m(u)=Fourier(H^2)(u)=psi/12-u/4+u^3/(6psi^2).

The last polynomial is obtained directly by integrating
`-z(u-z)/psi^2` over `u-psi/2 <= z <= psi/2`, with even reflection for negative `u`. This is a polarized odd derivative kernel, not another scalar retuning of `G^2`. In particular `m` is signed. Dropping its negative part would give the wrong cost.

For a real even fixed test `f` supported in Fourier space inside `(-1,1)`, the label-normalized restricted pair formula is

    E sum_j f(d_ij) = fhat(0)+integral |u| fhat(u)du+o(1).

Equivalently it is `f(0)+integral f(x)(1-sinc(pi x)^2)dx`. Taking `f=H^2` gives

    E C = psi/12-psi^3/60+o(1) = 121/3750+o(1).            (3)

The self contribution to this cost is zero. These Schwartz-approximation extensions have the same summable `O((1+|x|)^-2)` envelope as Fejer tests. They are within the fixed-band pair input and its sharp-dyad transfer used by neighboring `ordered_contacts`. Alternatively apply the explicit formula to `H^2` and Xu Lemma 4.3 by signed polarization. No conjectural higher moment is required for (3).

On the event `E_eta={partner within eta, A<=2+epsilon, |B|>=b}`, equations (2) and (3), for `b>beta(eta)`, imply

    limsup P(E_eta) <= (epsilon+alpha(eta))/(b-beta(eta))^2
                         * (121/3750).

With the moving eta just specified, `epsilon=1/100` and `b=1/20`, this is `242/1875`. For exact repeats no eta error is needed. The bound is normalized by all labels, not by the bad population. Nonnegative `C` is kept on every label, so no conditioned arithmetic theorem or moment-tail retention is used.

A useful further consequence for exact repeats, without thresholding `B`, is

    (E_bad |B|)^2 <= E_bad(A-2) * E_bad C
                     <= (121/3750+o(1)) E_bad(A-2).        (4)

Thus transverse fluctuations vanish in L1 on a nearly saturating repeated population. Equation (4) does not say that the population itself vanishes.

## 3. A joint actual-moment control, not separate mean fitting

The additional first and second moments used to construct the diagnostic law are

    E A = 79/30, Var A = 67/450,
    E B = 0, Var B = 1/750, Cov(A,B)=0.                   (5)

Here all equalities mean the fixed-height limiting moments. To check (5), write `J_w` for the prime witness with real weight `w(u)` as in Xu. Explicit formula gives `A=k(0)-2 Re J_k+o(1)` and `B=Im J_(u k)+o(1)`. Signed complex polarization of Xu Lemma 2.5 / Lemma 4.3 yields

    E J_w=-integral u w,
    E J_v conjugate(J_w)=integral u v w,
    E J_v J_w=0,

for the last identity here because the product length is `T^(2psi)=T^(4/5)<T`; different primes in a product have zero von Mangoldt main term, and repeated primes and prime powers are negligible. These identities also make the displayed real covariance zero. In particular the correct variance is `1/6-psi^2/9`, not `1/6`: forgetting the nonzero mean of `J_k` corrupts the control. The odd kernel does not require extending a theorem past its length budget. This is a fixed interior bandwidth throughout.

The exact diagnostic builds this *one joint law*:

* With probability `p=1/4`, `A=201/100`, and `B=+/-1/20` with balanced signs. Declare these labels to be in double sites.
* Otherwise, `A=2557/900 +/- sqrt(5231/202500)` with balanced signs and `B=+/-sqrt(17/18000)` independently with balanced signs.

Every `A` is greater than one. The law matches the entire uncentered degree-two moment table on `(1,A,B)`, not merely the marginal means. Its own self-only Gram requirement can be completed with mean C as small as `1384927/1375986125`, below `121/3750`. It therefore is not killed just by the existence of the self label.

But any completion satisfying the double-contact Gram condition must have

    E C >= p b^2/epsilon = 1/16 > 121/3750.

Thus no choice of a nonnegative `C`, correlated arbitrarily with this same law, can satisfy both (1) on its declared bad labels and the actual arithmetic cost (3). This excludes a concrete population law that survives the genuine arithmetic `(A,B)` covariance table. It is not a claim that this law matches moments of every shifted kernel or the mollified detectors.

At the count-only level the law has `x_1=1/4`: it passes `E B_bad h(k)<=0.2872593316` and every refitted count square budget since `V(t)>=1-p0>1/4`. Those neighboring budgets use a different kernel `g_star`. This comparison is only their count projection; the diagnostic does **not** identify `g_star` marks with the present `A` or assert a common full moment completion.

### Changed adverse case and limits

Change only the bad transverse amplitude to `1/40` and adjust the good B variance to retain its actual second moment. Then the required mean C becomes `1/64 < 121/3750`: the new first-moment transverse budget no longer excludes it. The checker verifies this changed control; it does not claim that it satisfies every remaining continuum or C-moment constraint.

The scalar quarter-density population with `B=0` is also untouched. No lower bound on transverse fluctuation conditional on contact has been obtained from Xu's detector mixed moments. Such a bound, or a further joint constraint excluding the small-B completion, is the remaining arithmetic gap. In particular we have neither a positive point-process law meeting all continuum constraints and all Xu moments, nor a proof that no such positive contact law exists. No Hardy-profile or Cameron-Martin floor is used here.

## 4. Execution, provenance and reproduction

`check_transverse.py` uses only Python stdlib and exact Fraction arithmetic, except decimal display. It checks the convolution independently at four rational lags, all constants and joint moments, the self-only surviving control, the transverse rejection and the changed adverse case. Two deliberately weakened exclusion inequalities fail at the intended assertion. `stdout.json` is the actual final run output. `execution.json` records runtime and source hashes.

From the repository root:

    python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/transverse_contacts/check_transverse.py

Execution was limited to one available CPU and a 600 MiB address-space cap. Source inputs were read only as data: the supplied `landing/xu-2611.34546v3.txt` and archive, Xu Sections 2.2, 3.1, 4.3, and the neighboring `MERGER_DENSITY.md`, `mean_scale_transfer`, and `ordered_contacts`.
