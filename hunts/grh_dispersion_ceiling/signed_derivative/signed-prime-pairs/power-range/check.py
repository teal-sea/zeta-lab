#!/usr/bin/env python3
"""Finite exact controls, not a proof of the analytic inputs."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, isqrt


def factors(n):
    out = Counter()
    for p in range(2, isqrt(n) + 1):
        while n % p == 0:
            out[p] += 1
            n //= p
    if n > 1:
        out[n] += 1
    return out


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def times(x, y):
    return x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0]


def bar(x):
    return x[0], -x[1]


def total(xs):
    s = (0, 0)
    for x in xs:
        s = add(s, x)
    return s


def norm(x):
    return sum(t*t for t in x)


def main():
    # log(n) is the vector (v_p(n))_p, so no floating-point comparison.
    # Complete integer range for z=2; independent Lambda oracle from factoring.
    z, k = 2, 6
    bound = z**k
    ns = list(range(1, bound+1)) + [3**j for j in range(4, 8)]
    divisors = {n: [d for d in range(1, n+1) if n % d == 0] for n in ns}
    logs = {n: factors(n) for n in divisors}
    primes = [n for n in divisors if logs[n] == {n: 1}]

    def hb(n, p, wrong_sign=False):
        a, mu = {m: logs[m][p] for m in divisors}, {1: 1, 2: -1}
        ans = 0
        for j in range(1, k+1):
            a = {m: sum(mu.get(d, 0)*a[m//d] for d in divisors[m])
                 for m in divisors}
            ans += (-1 if not wrong_sign and j % 2 == 0 else 1)*comb(k, j)*a[n]
            a = {m: sum(a[m//d] for d in divisors[m]) for m in divisors}
        return ans

    for n, p in product(range(1, bound+1), primes):
        assert hb(n, p) == int(set(logs[n]) == {p})
    assert hb(4, 2, wrong_sign=True) != 1
    assert hb(3**7, 3) != 1  # Outside z**6 there need not be equality.
    print(f'HB: {bound*len(primes)} exact coefficients; wrong sign and above-range controls detected')

    # An even, nonreal primitive character mod 17, induced to d=51.
    f, g = 17, 3
    d = f*g
    roots = ((1, 0), (0, 1), (-1, 0), (0, -1))
    values = {pow(3, j, f): roots[j % 4] for j in range(f-1)}
    assert len(values) == f-1 and values[f-1] == (1, 0)

    def chi(n):
        return values.get(n % f, (0, 0))

    def induced(n):
        return chi(n) if gcd(n, g) == 1 else (0, 0)

    misses = [0, 0, 0]
    for u, v, r in product(range(1, 20), repeat=3):
        direct = induced(u*v*pow(r, -1, d)) if gcd(r, d) == 1 else (0, 0)
        terms = [chi(u), chi(v), bar(chi(r))]
        mask = [gcd(n, g) == 1 for n in (u, v, r)]
        prod = times(times(*terms[:2]), terms[2])
        assert direct == (prod if all(mask) else (0, 0))
        for i in range(3):
            misses[i] += direct != (prod if all(mask[:i]+mask[i+1:]) else (0, 0))
    assert all(misses)
    a = {1: (1, 2), 3: (1, 0), 7: (0, 1), 17: (-1, 1)}
    c = {1: (3, 1), 5: (1, -3), 9: (1, 2)}
    conv = {}
    for u, r in product(a, c):
        conv[u*r] = add(conv.get(u*r, (0, 0)), times(a[u], bar(c[r])))
    A = total(times(a[u], chi(u)) for u in a)
    C = total(times(c[r], bar(chi(r))) for r in c)
    actual = total(times(w, chi(n)) for n, w in conv.items())
    assert actual == times(A, bar(C))
    assert norm(actual) == norm(times(A, C))
    bad = times(A, total(times(c[r], chi(r)) for r in c))
    assert norm(bad) != norm(actual)
    print(f'Masks: {19**3} triples; individual omitted-mask mismatches {misses}; wrong coefficient conjugation detected')

    # Rational analogues of real endpoints; floor+1/2 for the q-test only.
    edges = [Q(4), Q(9, 2), Q(24, 5), Q(5), Q(16, 3), Q(6)]
    windows = 0
    for a0, b0 in product(edges, repeat=2):
        if a0 > b0:
            continue
        windows += 1
        sharp = [n for n in range(3, 8) if a0 < n <= b0]
        shifted = [n for n in range(3, 8) if a0//1+Q(1, 2) < n <= b0//1+Q(1, 2)]
        assert sharp == shifted
        assert all(abs(n-(e//1+Q(1, 2))) >= Q(1, 2)
                   for n, e in product(range(3, 8), (a0, b0)))
    n = 5
    assert not (Q(n) < n <= Q(6)) and Q(4) < n <= Q(n)
    assert [m for m in range(3, 8) if abs(m-n) <= Q(1, 10)] == [n]
    assert not [m for m in range(3, 8) if Q(9, 2) < m <= Q(24, 5)]
    # One prime power has base dividing r but is still charged when s>q.
    p, r, dd, s = 7, 2, 3, 8
    assert p > r and s > dd*r and gcd(s, dd) == 1 and gcd(s, r) != 1
    assert factors(s) == {2: 3}
    print(f'Endpoints: {windows} half-integer window controls, both product ties and empty window; r-dividing power retained')

    # Exhaust all ordered compositions of 1.60 at increments 0.1 with
    # individual exponents <=0.64; include the special exact thresholds too.
    def compositions(n):
        if n == 0:
            yield ()
        for x in range(1, min(n, 6)+1):
            for tail in compositions(n-x):
                yield (Q(x, 10),)+tail

    def select(xs):
        hit = next((x for x in xs if Q(1, 2) <= x <= Q(16, 25)), None)
        if hit is not None:
            return hit
        prefix = Q(0)
        for x in xs:
            prefix += x
            if prefix >= Q(1, 2):
                return prefix
        raise AssertionError('no prefix')

    cases = 0
    extras = [(Q(0), Q(16, 25), Q(16, 25), Q(8, 25)),
              (Q(49, 100), Q(49, 100), Q(49, 100), Q(13, 100))]
    for xs in compositions(16):
        y = select(xs)
        assert Q(1, 2) <= y <= 1 and sum(xs)-y >= Q(3, 5)
        cases += 1
    assert [select(xs) for xs in extras] == [Q(16, 25), Q(98, 100)]
    print(f'Grouping: {cases} grid partitions in order and 2 exact threshold/stress cases')

    Texp, Y, X, D, U, V, P = map(Q, ('1', '0.60', '1.60', '0.55', '0.50', '0.60', '0.50'))
    eps = Q(1, 101)
    assert 2*(D-eps)-U-Y == -2*eps
    assert D-V == -Q(1, 20)
    assert 4*(D-eps)-X-Y == -4*eps
    assert 4*D-X-Y == 0 and 4*(D+eps)-X-Y == 4*eps
    assert D-Y+X-Q(16, 25) == Q(91, 100)
    assert 2*D-Y == Q(1, 2)
    assert D-Y+(X+P)/2 == Texp
    assert Q(11, 25) < (Q(3, 10)+Y)/2
    sq1, sq2 = 4+13**2-1, 6+14**2-1
    log_sieve = (sq1+sq2+1)//2+1+1+2+13+1+2
    assert (sq1, sq2, log_sieve) == (172, 201, 207)
    assert (210-220, 7-220) == (-10, -213)
    print('Ledger: Type I 91/100; prime powers exponent 1 with L^7 total; sieve L^207; adverse term grows as T^(4 delta)')


if __name__ == '__main__':
    main()
