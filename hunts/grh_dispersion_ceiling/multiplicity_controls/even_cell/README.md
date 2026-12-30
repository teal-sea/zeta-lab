# Which part of the paired prime sum carries the sign?

**Keep the correction for each shift.** Pairing positive and negative shifts lets us use only even multiplicative characters inside one cell. It does not let us subtract the reference only from the mean. Even the smallest nontrivial cell shows an exact bias if we do that.

## The sum in the lab

Use [the fixed-phase note](../../fixed_phase/README.md), section 1, for the paired sum this cell sits inside. For each ordered prime pair p,q ≤ X^0.9 write N=pq, K=⌊N/X^0.99⌋, L=log X and C(v)=∫ W(t)cos(2πtv)dt. For X > 2^(100/9), K ≤ p X^(-0.09) < p/2. If p=2 the sum is empty. Otherwise put h=(p−1)/2. For k=1,…,h set

    a(k) = C(kX/N)/C(0) if k ≤ K, zero otherwise,
    b(k) = Λ(N+k) + Λ(N−k),
    r(k) = b(k) − 2 S(k).

Λ includes prime powers. The prime-pair singular series S(k) is zero for odd k, and for even k is 2 C₂ times the product of (ℓ−1)/(ℓ−2) over odd prime divisors ℓ of k. Here C₂ = ∏_{ℓ>2 prime} (1−1/(ℓ−1)²). The pair contributes `−log(p)log(q)/(N L³)` times `∑ a(k)r(k)` to the signed discrepancy. k=0 is excluded, even when p=q. This is the analytic cutoff, not the lab's separate finite experiment with a frozen list of shifts.

## Exact decomposition

The h representatives are the nonzero residues modulo p up to sign. Their character group E consists of the even Dirichlet characters. Since the weight is the same at either sign, pairing first discards no information. For χ in E let Rχ=∑ r(k)χ(k) and Aχ=∑ a(k)χ(k), both over the full h representatives. Character orthogonality gives

    ∑ a r = (1/h) ∑χ Rχ conjugate(Aχ)
          = h mean(a) mean(r) + ∑ (a−mean(a))(r−mean(r)).

Indeed the character sum over χ of χ(k) conjugate(χ(j)) is h if k=j and zero otherwise. The principal character gives just the first term. By the same identity ∑χ |Rχ|² = h ∑ r²; omitting the principal character gives h ∑ (r−mean(r))². The absolute value of the second term is at most the product of the two centered Euclidean norms. It is a signed covariance, not an automatic saving. Subtracting S before expanding, or equivalently subtracting its transform in every mode, matters.

## A cell where the shortcut fails

For p=5, q=3, X=10, direct integer comparison gives K=1. Use the basis test a=(1,0); the lab's weight simply scales it by C(2/3)/C(0). At shift 1 the numbers are 14 and 16, at shift 2 they are 13 and 17. Thus

    b = (log 2, log 13 + log 17),
    r = (log 2, log 13 + log 17 − 4 C₂).

The principal and quadratic contributions are (r₁+r₂)/2 and (r₁−r₂)/2. They sum to log 2. Subtracting only the principal projection of 2S from b gives log 2 − 2 C₂ instead. Replacing r by its constant mean preserves the principal term and makes the quadratic term zero. Run `python3 -IB check_even_cell.py` with SymPy; `checks.log` records the exact identities.

This is one finite cell, not the phase detector and not a bound on zeta. It reduces the family of modes for this sum. It does not explain the sign of a different window, prove an upper limit of 119/3000 for the full discrepancy, or increase a proportion of simple zeta zeros. The covariance estimate is the character calculation above. An energy bound for the full signed discrepancy is not proved here.
