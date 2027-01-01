#!/usr/bin/env python3
"""Finite exact checks (stdlib only)."""
from collections import Counter
from fractions import Fraction as F
from math import floor, gcd


def points(a, b):
    return range(floor(a) + 1, floor(b) + 1)


def partition(y, alpha, upper):
    root = (y / 2, y)
    scale, parents = 1, [root]
    while True:
        rectangles, children = [], []
        final = y / (2 * scale) < 1
        for a, b in parents:
            if final:
                for q in points(a, b):
                    # A zero-width q interval denotes precisely this singleton.
                    rectangles.append((F(q), F(q), 2 * alpha * a if upper else alpha * q,
                                       2 * alpha * q if upper else alpha * b))
            else:
                c = (a + b) / 2
                rectangles.append((c, b, 2 * alpha * a, 2 * alpha * c) if upper
                                  else (a, c, alpha * c, alpha * b))
                children.extend(((a, c), (c, b)))
        yield scale, rectangles
        if final:
            break
        scale, parents = 2 * scale, children


def geometry():
    fixtures = total_pairs = exact_lower = exact_upper = singleton = 0
    for y in sorted({F(a, b) for a in range(2, 30) for b in (1, 2, 3, 5)}):
        for alpha in (F(1, 3), F(1, 2), F(5, 6), F(1), F(3, 2), F(3)):
            fixtures += 1
            observed = Counter()
            for upper in (False, True):
                for j, rects in partition(y, alpha, upper):
                    qs, ms = set(), set()
                    assert len(rects) <= j
                    for a, b, c, d in rects:
                        assert 0 <= b - a <= y / (2 * j)
                        assert 0 <= d - c <= alpha * y / j
                        qset = {int(a)} if a == b else set(points(a, b))
                        mset = set(points(c, d))
                        assert not (qs & qset or ms & mset)
                        qs.update(qset)
                        ms.update(mset)
                        singleton += a == b
                        observed.update((q, m) for q in qset for m in mset)
            qset = list(points(y / 2, y))
            expected = Counter((q, m) for q in qset for m in points(alpha * q, 2 * alpha * q))
            assert observed == expected, (y, alpha, observed - expected, expected - observed)
            exact_lower += sum((alpha * q).denominator == 1 for q in qset)
            exact_upper += sum((2 * alpha * q).denominator == 1 for q in qset)
            total_pairs += len(expected)
    assert exact_lower and exact_upper and singleton
    print(f"partition: {fixtures} fixtures, {total_pairs} accepted pairs, "
          f"{exact_lower} integral lower cuts, {exact_upper} integral upper cuts, "
          f"{singleton} terminal singleton rectangles")


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mu(n):
    sign, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            sign = -sign
            if n % p == 0:
                return 0
        p += 1
    return -sign if n > 1 else sign


def inverse(a, n):
    return pow(a, -1, n) if n > 1 else 0


def units():
    pairs = terms = 0
    for q in range(1, 101):
        if not mu(q):
            continue
        for d in divisors(q):
            r = q // d
            for m in range(1, 2 * q + 1):
                pairs += 1
                net_sign = 0
                for h in divisors(gcd(m, d)):
                    for k in divisors(gcd(m, r)):
                        n, v, j = d // h, r // k, m // (h * k)
                        # Integer difference is equality of additive phases.
                        assert (F(m * inverse(r, d), d) - F(j * inverse(v, n), n)).denominator == 1
                        sign = mu(n) * mu(v)
                        assert sign == mu(q) * mu(h) * mu(k)
                        net_sign += sign
                        terms += 1
                assert net_sign == (mu(q) if gcd(m, q) == 1 else 0)
    print(f"unit expansion: {pairs} (q,d,m) cases, {terms} exact transformed phase/sign terms")


def exponents():
    yexp, min_x, kexp, eexp = F(3, 5), F(1, 20), F(3, 100), F(3, 100)
    assert 1 - yexp / 2 == F(7, 10)
    assert yexp / 2 - kexp - eexp >= min_x
    assert min_x / 4 - 2 * F(1, 400) == F(3, 400)
    # Affine expressions as (slope in B, constant). Include two scale sums.
    prefactor = 7 + 1 + 3 + 2
    j_star, a0, c = (2, 40), (1, 20), (1, 20)
    log_losses = [(-F(j_star[0], 2), prefactor - F(j_star[1], 2)),
                  (-a0[0], prefactor - a0[1]), (-c[0], prefactor + 2 - c[1])]
    assert log_losses == [(-1, -7), (-1, -7), (-1, -5)]
    assert kexp / 4 == eexp / 4 == F(3, 400)
    print("loss ledger: final log exponents -B-7, -B-7, -B-5; both divisor tails save T^(-3/400)")


if __name__ == "__main__":
    geometry()
    units()
    exponents()
