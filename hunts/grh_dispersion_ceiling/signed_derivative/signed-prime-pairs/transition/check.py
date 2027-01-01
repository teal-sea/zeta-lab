#!/usr/bin/env python3
"""Finite exact controls for the transition proof (stdlib only)."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt


def prime(n):
    return n >= 2 and all(n % k != 0 for k in range(2, isqrt(n) + 1))


def squarefree(n):
    return all(n % (k * k) != 0 for k in range(2, isqrt(n) + 1))


def dyadic_collision_control():
    P, Y = 64, 1280
    primes = [p for p in range(P + 1, 2 * P + 1) if prime(p)]
    classes = defaultdict(list)
    totals = [0, 0]
    for D in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        R = F(Y, D)
        grouped = defaultdict(list)
        individual = F(0)
        naive = defaultdict(F)
        max_size = 0
        for d in range(D + 1, 2 * D + 1):
            for r in range(Y // (2 * d) + 1, Y // d + 1):
                q = d * r
                if not squarefree(q):
                    continue
                assert R / 4 < r <= R and gcd(d, r) == 1
                phi_r = sum(gcd(k, r) == 1 for k in range(1, r + 1))
                # Bounded rational taper surrogate, vanishing at q=Y.
                w = F(Y - q, Y * q * phi_r)
                assert w <= 8 * F(r, phi_r) / (Y * R)
                for p in primes:
                    if gcd(p, q) != 1:
                        continue
                    a = p * pow(r, -1, d) % d
                    f = F(a, d)
                    assert f.denominator == d and gcd(p, r) == 1
                    grouped[d, a].append((p, r))
                    naive[f] += w
                    individual += w * w
                    totals[0] += 1
        for (d, a), members in grouped.items():
            classes[d, a].extend(members)
            max_size = max(max_size, len(members))
            # Cross-product oracle: for each anchor every determinant gives
            # exactly one listed (p',r'), and every j lies in its bound.
            j_max = 2 * P * Y // (D * d)
            for p, r in members:
                assert (p - a * r) % d == 0
                multiplier = d * pow(r, -1, p)
                js = set()
                for pp, rr in members:
                    j, rem = divmod(p * rr - pp * r, d)
                    assert rem == 0 and j not in js and abs(j) <= j_max
                    assert (j == 0) == ((p, r) == (pp, rr))
                    assert (pp + j * multiplier) % p == 0
                    js.add(j)
                totals[1] += len(js)
        assert len(naive) == len(grouped)
        assert max_size <= 1 + 4 * P * R / D
        assert sum(w * w for w in naive.values()) <= max_size * individual
    legal = max(len(m) for (d, _), m in classes.items() if d == 5)
    assert legal > 1  # Cannot replace the collision factor by injectivity.
    pairs_with_gcd_removed = [(p, 2 * p) for p in primes]
    p0, r0 = pairs_with_gcd_removed[0]
    assert all(squarefree(5 * r) and Y / 2 < 5 * r <= Y and gcd(5, p * r) == 1
               for p, r in pairs_with_gcd_removed)
    bad = Counter((p * pow(r, -1, 5) % 5, p0 * r - p * r0)
                  for p, r in pairs_with_gcd_removed)
    assert bad == {(3, 0): len(primes)} and len(primes) > 1
    assert squarefree(67 * 11) and Y / 2 < 67 * 11 <= Y
    assert F(67 * pow(11, -1, 67) % 67, 67).denominator == 1
    print(f"collision: {totals[0]} eligible triples; {totals[1]} ordered same-frequency pairs")
    print(f"adverse: legal d=5 maximum class {legal}; dropping (p,r)=1 gives {len(primes)} at j=0")
    print("adverse: allowing p=d=67 reduces its frequency to denominator 1")

    # Collision-free slice: even without any grouping loss, counting all
    # integers instead of primes increases the exact unweighted energy.
    d, r = 257, 3
    assert Y / 2 < d * r <= Y and squarefree(d * r)
    def energy(values):
        counts = Counter(F(p * pow(r, -1, d) % d, d) for p in values if gcd(p, d * r) == 1)
        assert all(c == 1 for c in counts.values())
        return sum(c * c for c in counts.values())
    ep, ei = energy(primes), energy(range(P + 1, 2 * P + 1))
    assert 0 < ep < ei
    print(f"density: injective d={d},r={r}; prime energy {ep}, all admissible integers {ei}, ratio {F(ei, ep)}")


def spacing_control():
    Q = 40
    points = sorted(F(a, d) for d in range(1, Q + 1) for a in range(d) if gcd(a, d) == 1)
    wrapped = points[1:] + [1 + points[0]]
    min_gap = min(y - x for x, y in zip(points, wrapped, strict=True))
    assert min_gap == F(1, Q * (Q - 1)) and min_gap >= F(1, Q * Q)
    print(f"spacing: {len(points)} distinct reduced fractions, minimum circular gap {min_gap}")


def sharp_endpoint_control():
    # Coefficients in the basis (1, 2cos(2pi/5)), using the real cyclotomic
    # relation 1 + 2cos(2pi/5) + 2cos(4pi/5) = 0. Keep each log s formal.
    def centered_five(a):
        c0, c1 = [(F(1), F(0)), (F(0), F(1, 2)), (F(-1, 2), F(-1, 2)),
                  (F(-1, 2), F(-1, 2)), (F(0), F(1, 2))][a % 5]
        return c0 + F(1, 4), c1
    assert tuple(map(sum, zip(*(centered_five(a) for a in range(1, 5))))) == (0, 0)
    assert F(1) - F(1, 1) == 0  # d=1, with mu(1)=phi(1)=1
    b, companion = (67, 131), (71, 133)
    a = 2
    for p, r in (b, companion):
        assert prime(p) and squarefree(5 * r) and gcd(p, 5 * r) == 1
        assert 640 < 5 * r <= 1280 and p * pow(r, -1, 5) % 5 == a
    p, r = b
    lower = next(s for s in range(1400, 1500) if prime(s))
    upper = next(s for s in range(2800, 3000) if prime(s))
    for marker, scale, at_lower in ((lower, F(p * lower, 5 * r), True),
                                    (upper, F(p * upper, 10 * r), False)):
        # scale stands for T/(2pi); no floating-point endpoints or logs.
        universe = range(1281, 3001)
        full = {s: centered_five(a * s) for s in universe if prime(s)}
        def extract(pair):
            pp, rr = pair
            lo, hi = (5 * rr * scale / pp, 10 * rr * scale / pp)
            direct = {s: v for s, v in full.items() if 5 * rr * scale < pp * s <= 10 * rr * scale}
            prefix_difference = {s: v for s, v in full.items() if s <= hi and not s <= lo}
            assert direct == prefix_difference
            return direct, lo, hi
        first, lo, hi = extract(b)
        second, lo2, hi2 = extract(companion)
        assert min(lo, lo2) > 1280 and max(hi, hi2) < 3000
        assert full[marker] != (0, 0)
        assert marker == (lo if at_lower else hi)
        assert (marker in first) != (marker in second)
        assert (marker in first) == (not at_lower)
        print(f"sharp endpoint: prime {marker} at {'lower (open)' if at_lower else 'upper (closed)'}; "
              f"same-frequency membership {int(marker in first)}/{int(marker in second)}")


def exponent_control():
    # Monomial exponents of T, P, Y, L, B_*; N=YT/P.
    T, P, Y, L, B = (tuple(F(i == j) for i in range(5)) for j in range(5))
    def mul(*vectors):
        return tuple(map(sum, zip(*vectors, strict=True)))
    def pow_(k, vector):
        return tuple(k * x for x in vector)
    N = mul(Y, T, pow_(-1, P))
    Q2 = mul(P, Y, pow_(2, B))
    e_low = mul(pow_(2, P), pow_(-2, Y))
    e_high = mul(e_low, pow_(-1, L), pow_(2, B))
    m_base = mul(pow_(2, N), L)
    m_extra = mul(Q2, N, L)
    def cost(e, m):
        return mul(L, pow_(F(1, 2), mul(e, m)))
    low, high, extra = cost(e_low, m_base), cost(e_high, m_base), cost(e_high, m_extra)
    assert low == mul(T, pow_(F(3, 2), L))
    assert high == mul(T, L, B)
    assert extra == mul(pow_(F(1, 2), T), P, L, pow_(2, B))
    # Count P-blocks on the first two, but sum P/sqrt(T) on the last.
    total = (mul(low, L), mul(high, L), mul(extra, pow_(-1, P), pow_(F(1, 2), T)))
    assert tuple((v[3], v[4]) for v in total) == ((F(5, 2), 0), (2, 1), (1, 2))
    assert all(v[:3] == (1, 0, 0) for v in total)
    assert max(v[3] + v[4] for v in total) == 3
    for a in (F(-1), F(0), F(1, 2), F(99, 100)):
        assert max(v[3] + v[4] * max(a, 0) for v in total) < 3
    low_exp = total[0][3]
    assert low_exp + F(1, 2) == 3  # Losing prime p density or paying each low block separately.
    print("losses: T*(L^(5/2) + L^2*B_* + L*B_*^2); B=L or either low-block half-log lesion reaches L^3")


if __name__ == "__main__":
    dyadic_collision_control()
    spacing_control()
    sharp_endpoint_control()
    exponent_control()
    print("PASS: finite structural controls; not an asymptotic test")
