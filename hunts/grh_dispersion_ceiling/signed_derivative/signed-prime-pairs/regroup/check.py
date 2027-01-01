#!/usr/bin/env python3
"""Exact finite illustrations for README.md; no floating-point arithmetic."""
from fractions import Fraction as Q
from functools import cache
from math import comb, gcd


def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for tail in partitions(n - k, k):
            yield (k,) + tail


def subset_sums(xs):
    poss = {0}
    for x in xs:
        poss |= {v + x for v in poss}
    return poss


def merge_subset(xs, a, b):
    xs = list(xs)
    while True:
        for x in xs:
            if a <= x <= b:
                return x
        pair = next(((i, j) for i, x in enumerate(xs) for j in range(i)
                     if x + xs[j] <= b), None)
        assert pair is not None
        i, j = pair
        x = xs.pop(i) + xs.pop(j)
        xs.append(x)


def exponents():
    count = 0
    for xs in partitions(40, 16):
        u = merge_subset(xs, 10, 16)
        assert 10 <= u <= 16 and u in subset_sums(xs)
        count += 1
    assert not subset_sums((10,) * 4) & set(range(11, 17))
    assert not subset_sums((8,) * 5) & set(range(10, 16))
    print(f"partition_grid_denominator=25 partitions={count} endpoint_fixtures=2")

    x, y, d, umin, umax = Q(8, 5), Q(3, 5), Q(1, 2), Q(2, 5), Q(16, 25)
    mins = (x - umax, umin, y - d)
    v, u, r = mins
    mixed = (d - v, 2*d - x, 2*d - v - r, 4*d - x - y)
    assert mixed == (Q(-23, 50), Q(-3, 5), Q(-3, 50), Q(-1, 5))
    assert 2*d - u - y == 0  # With d = 1/2 - epsilon: -2 epsilon.
    prime_power = d-y+(x+d)/2
    smooth = (d-y+x-umax, 2*d-y)
    assert prime_power == Q(19, 20) and smooth == (Q(43, 50), Q(2, 5))
    assert (Q(33, 100) + y)/2 == Q(93, 200)
    print("mixed_exponents=" + ",".join(map(str, mixed)))
    print(f"prime_power_exponent={prime_power} smooth_exponents={smooth[0]},{smooth[1]}")


def mu(n):
    sign = 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
        p += 1
    return -sign if n > 1 else sign


def hb():
    z = 3
    bound = z**6
    unit = [0, 1] + [0]*(bound - 1)
    ones = [0] + [1]*bound
    mob = [0] + [mu(n) if n <= z else 0 for n in range(1, bound + 1)]

    def conv(a, b):
        c = [0]*(bound + 1)
        for m in range(1, bound + 1):
            if a[m]:
                for n in range(1, bound//m + 1):
                    c[m*n] += a[m]*b[n]
        return c

    def val(n, p):
        k = 0
        while n % p == 0:
            k += 1
            n //= p
        return k

    powers = []
    left, right = unit, unit
    for j in range(1, 7):
        left = conv(left, mob)
        powers.append(conv(left, right))
        right = conv(right, ones)
    for p in (2, 3, 5, 7, 11):
        got = [0]*(bound + 1)
        log = [0] + [val(n, p) for n in range(1, bound + 1)]
        for j, a in enumerate(powers, 1):
            for k, c in enumerate(conv(a, log)):
                got[k] += (-1)**(j - 1)*comb(6, j)*c
        want = [0]*(bound + 1)
        n = p
        while n <= bound:
            want[n] = 1
            n *= p
        assert got == want
    print(f"heath_brown_order=6 cutoff={z} coefficients_checked={5*bound}")


def divmod_monic(a, b):
    a = list(a)
    q = [0]*max(0, len(a)-len(b)+1)
    for k in range(len(q)-1, -1, -1):
        q[k] = a[k+len(b)-1]
        for j, t in enumerate(b):
            a[k+j] -= q[k]*t
    while a and not a[-1]:
        a.pop()
    return q, a


@cache
def cyclotomic(n):
    a = [-1] + [0]*(n-1) + [1]
    for k in range(1, n):
        if n % k == 0:
            a, rem = divmod_monic(a, cyclotomic(k))
            assert not rem
    return a


def zero_at_root(terms, order):
    a = [0]*order
    for power, coeff in terms:
        a[power % order] += coeff
    return not divmod_monic(a, cyclotomic(order))[1]


def kernel():
    # Even nonreal character of order three modulo seven, induced to 35.
    f, g = 7, 5
    d = f*g
    order = 3*d
    idx = {pow(3, j, f): j % 3 for j in range(6)}
    assert idx[-1 % f] == 0 and idx[g] != 0
    direct = [(3*a-d*idx[a % f], 1) for a in range(d) if gcd(a, d) == 1]
    crt = [(order//f*a-d*(idx[a]+idx[g]), mu(g)) for a in range(1, f)]
    assert zero_at_root(direct + [(a, -c) for a, c in crt], order)
    lesion = [(order//f*a-d*idx[a], mu(g)) for a in range(1, f)]
    assert not zero_at_root(direct + [(a, -c) for a, c in lesion], order)
    hits = 0
    for d in (6, 10, 30, 35, 42):
        units = [a for a in range(d) if gcd(a, d) == 1]
        for a in units:
            direct = [(a*v, 1) for v in units]
            assert zero_at_root(direct + [(0, -mu(d))], d)
            expansion = [(a*v, mu(h)) for h in range(1, d+1) if d % h == 0
                         for v in range(0, d, h)]
            assert zero_at_root(expansion[:-1], d)  # all nonzero frequencies
            assert expansion[-1] == (0, mu(d))
            hits += 1
    print(f"crt_induction=pass missing_multiplier_lesion=rejected centered_periods={hits}")


def cutoffs():
    ties = 0
    eta = Q(1, 10000)
    for Y in (Q(56), Q(113, 2), Q(57), Q(229, 4)):
        for q in range(1, 65):
            lo, hi = Y/2, Y
            L0, H0 = lo//1 + Q(1, 2), hi//1 + Q(1, 2)
            assert (lo < q <= hi) == (L0 < q <= H0)
            assert min(abs(q-L0), abs(q-H0)) >= Q(1, 2)
            if not (lo < q <= hi):
                continue
            # Rational moving-window proxy; exercises endpoint ties exactly.
            l, h = Q(7*q, 3), Q(14*q, 3)
            xs = range(l//1-1, h//1+3)
            for b in (l, h):
                assert 2*eta*b < 1
                assert sum(abs(m-b) <= eta*b for m in xs) <= 1
            for m in xs:
                if m == l or m == h:
                    assert (l < m <= h) == (m == h)
                    ties += 1
    assert ties > 0
    print(f"half_integer_cutoffs=pass moving_window_integer_ties={ties}")


if __name__ == '__main__':
    exponents()
    hb()
    kernel()
    cutoffs()
    print('PASS: exact finite illustrations (not verification of analytic bounds)')
