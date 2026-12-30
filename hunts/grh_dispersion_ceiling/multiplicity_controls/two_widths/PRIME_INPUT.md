# Feeding the two-width measurement with the release's prime weights

**What we use.** Hypothesis: RH throughout. The weighted prime signal below follows the shape in `constantterm/gln`, `ForMathlib/Analysis/Mellin/PrimePowerWeight.lean` and `ForMathlib/LFunction/PrimeError.lean` (the weight, its Mellin transform, and truncation by prime base). No rate of convergence of a fixed-frequency limit is assumed. The formulas are written out here. They feed the two-width integral in [README.md](README.md). This is an analytic reduction, not a practical instruction to enumerate the required primes, and not a sampling at a list of known zeros.

## Undo the known smoothing

Fix q>1 and an integer Q≥(2q)². In the notation of the release let

    b(x) = 8 length{ l in (1,9/8] : l < x ≤ q l },
    B(y) = ∫₀^∞ b(yx)b(x) dx,
    W_d(s) = (d^s−1)/s,  V(s) = 8 W_q(s) W_{9/8}(1+s),
    K(s) = V(s)V(1−s),  c = K(1) = (17/16)(q−1)log q.

The removable values of W are by continuity. B has compact support away from zero and bounded variation: b is piecewise linear, supported in [1,9q/8], and integration against b(x)dx preserves a finite variation bound. Substitution gives ∫ B(y)y^(s−1)dy = K(s), first integrating the trapezoid for V. Define the following rational prime-power signal before the e^(−u/2) normalization, and its transform:

    A(u) = ∑_{p>Q, j≥1} log(p) B(p^j e^(−u)) − c(e^u+1),
    H(s) = ∫₀^∞ A(u)e^(−s u)du,   M_Q(s) = ∑_{p≤Q} log(p)/(p^s−1),
    d(s) = 1/(s−1) + 1/s.

For Re s>1 substitute y=p^j e^(−u). Since p>Q>9q/8 the integral includes the full support. Summing absolutely and using the Euler product gives

    H(s) = K(s)[−ζ′/ζ(s) − M_Q(s)] − c d(s).

For the extension, use the standard RH estimate ψ(x)=x+O(√x log²(2x)) for the von Mangoldt summatory function. Integrate against B(x e^(−u)) by parts. The main term is c e^u. Removing the finitely many prime bases ≤Q costs O_{q,Q}(1) as only a bounded number of their powers lie in a fixed-ratio interval. Consequently A(u)=O_{q,Q}(e^(u/2)(1+u)²) for u≥0. This proves absolute convergence and analyticity for Re s>1/2, so the displayed identity continues there, with the pole terms combined at 1. No Dirichlet series is summed past absolute convergence.

For s=1/2+b₀+it with b₀=a or 2a, 0<a≤1/8, set

    F(s) = d(s) − (log π)/2 + (Γ′/Γ)(s/2)/2
           − M_Q(s) − [H(s)+c d(s)]/K(s).

This equals ξ′/ξ(s) for ξ(s)=s(s−1)π^(−s/2)Γ(s/2)ζ(s)/2. In particular the two real parts in the measurement need no input zero list. All signs and both pole terms matter. The analytic difficulty now sits in their squared integral, not in an assertion about a single spectral line.

## Finite cutoff and the price of the inversion

Let L=log T, a=2π/L² and take T sufficiently large. On t in [T/2,3T], |K(s)| is bounded above and below by positive constants depending on q times T^(−4). Indeed the real parts of s, 1−s, 1+s and 2−s stay positive and bounded away from zero, so |d^z−1| is bounded below by d^Re(z)−1 for each fixed base d>1. Each of the four denominators has size comparable to T.

Truncate H at U=6L/a, keeping the analytic corrections above unchanged. The tail after division by K is uniformly

    O_{q,Q}(T⁴ e^(−aU) [(1+U)²/a + 2(1+U)/a² + 2/a³])
      = O_{q,Q}(T^(−2) L⁸).

On an interval of length O(T) in the stated range, the error in the square root of the normalized two-width energy is thus O_{q,Q}(√(aT) T^(−2)L⁸)=o(1), by the triangle inequality. Here the normalizing factor multiplying the integral is proportional to a. The bound also holds when both widths use the **same** cutoff U. No zero spacing estimate was used.

This is a finite prime expression, but the support allows prime powers up to (9q/8) exp(U), with U of order log³ T. That cost is exactly why this is not a short-prime solution. A sharp upper bound for the energy does not follow from controlling the cutoff error.

## Inputs and provenance

* `constantterm/gln`, `ForMathlib/Analysis/Mellin/PrimePowerWeight.lean`: the prime-power weight whose shape is used for b, B, and K.
* `constantterm/gln`, `ForMathlib/LFunction/PrimeError.lean`: truncation by prime base and the two main terms. On prime powers the complement of the (Q+1)-smooth numbers is precisely p>Q.
* The tail bound above is the classical RH estimate for ψ, stated in this note. It is not a uniformity claim about another lemma.
* The completed-product pairing used by the two-width integral is the identity in [README.md](README.md), under RH. Nothing further is imported.
