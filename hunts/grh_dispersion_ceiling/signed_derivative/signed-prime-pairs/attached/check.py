#!/usr/bin/env python3
"""Exact finite regression controls; not a numerical test of any sieve/PNT."""
from collections import defaultdict
from fractions import Fraction as Q
from math import gcd, prod
import sys


I = ((1, 0), (0, 1), (-1, 0), (0, -1))


def gauss(terms):
    z = [0, 0]
    for w, exponent in terms:
        for j, a in enumerate(I[exponent % 4]):
            z[j] += w * a
    return tuple(z)


def times(x, y):
    a, b = x
    c, d = y
    return (a*c - b*d, a*d + b*c)


def exp_char(n, j, h):
    # Units mod 15 are the product of those mod 5 and mod 3.
    log5 = {1: 0, 2: 1, 4: 2, 3: 3}
    return j*log5[n % 5] + 2*h*(n % 3 == 2)


def cyclo15(terms):
    # At a primitive fifteenth root: z^8-z^7+z^5-z^4+z^3-z+1=0.
    coeff = [Q(0)]*15
    phi15 = (1, -1, 0, 1, -1, 1, 0, -1, 1)
    for weight, exponent in terms:
        coeff[exponent % 15] += weight
    for k in range(14, 7, -1):
        c = coeff[k]
        for j, a in enumerate(phi15):
            coeff[k-8+j] -= c*a
    return tuple(coeff[:8])


def ratio_and_characters():
    d = 15
    units = [a for a in range(d) if gcd(a, d) == 1]
    p = [(5, 9), (7, 3), (11, 2), (13, -2), (17, 1), (19, 4)]
    r = [(7, -1), (11, 3), (14, 2), (10, 5), (17, 5), (19, -4), (23, 1), (26, -3)]
    full = [(n, m, a*b) for n, a in p for m, b in r if gcd(n*m, d) == 1]
    forbidden = [(n, m, w) for n, m, w in full if m % n == 0]
    valid = [(n, m, w) for n, m, w in full if m % n]
    assert forbidden and valid

    def group(rows):
        cells = defaultdict(int)
        for n, m, w in rows:
            cells[n*pow(m, -1, d) % d] += w
        return [cells[a] for a in units]

    def center(xs):
        return [x-Q(sum(xs), len(xs)) for x in xs]

    x, y = group(full), group(valid)
    assert [a-b for a, b in zip(x, y)] == group(forbidden)
    assert len(forbidden) <= sum(max(m for m, _ in r)//n for n, _ in p)
    saw_phase = False
    minus_lesion = False
    for s in (31, 37, 41):
        by_sign = []
        for sign in (-1, 1):
            assert cyclo15((1, sign*s*a) for a in units) == cyclo15([(1, 0)])
            for rows, vec in ((full, x), (valid, y)):
                direct = [(w, sign*s*n*pow(m, -1, d)) for n, m, w in rows]
                direct.append((-Q(sum(w for _, _, w in rows), len(units)), 0))
                grouped = [(w, sign*s*a) for a, w in zip(units, center(vec))]
                assert cyclo15(direct) == cyclo15(grouped)
                if rows is full:
                    by_sign.append(cyclo15(grouped))
                    wrong = grouped + [(2*Q(sum(vec), len(units)), 0)]
                    minus_lesion |= cyclo15(direct) != cyclo15(wrong)
        # For a nonreal common coefficient i, the cosine projection is i
        # times the symmetric average, not real-part projection of i*E_+.
        saw_phase |= by_sign[0] != by_sign[1] and any(a+b for a, b in zip(*by_sign))
    assert minus_lesion and saw_phase

    energy = 0
    swapped = False
    mask_lesion = False
    for j in range(4):
        for h in range(2):
            f = (5 if j else 1)*(3 if h else 1)
            k = d//f
            raw = gauss((w, -exp_char(a, j, h)) for w, a in zip(x, units))
            centred = gauss((w, -exp_char(a, j, h)) for w, a in zip(center(x), units))
            sample_principal = f == 1
            assert centred == ((0, 0) if sample_principal else raw)
            energy += sum(u*u for u in centred)
            # Values at integers coprime to f; the unused CRT component
            # is ignored, including when n is not a unit at that prime.
            def primitive(n):
                return (j*{1: 0, 2: 1, 4: 2, 3: 3}[n % 5] if j else 0) + 2*h*(n % 3 == 2)

            def short(seq, sign, mask=True):
                return gauss((w, sign*primitive(n)) for n, w in seq
                             if gcd(n, f) == 1 and (not mask or gcd(n, k) == 1))

            assert raw == times(short(p, -1), short(r, 1))
            swapped |= raw != times(short(p, 1), short(r, -1))
            mask_lesion |= f in (3, 5) and raw != times(short(p, -1, False), short(r, 1, False))
    assert sum(x) != 0 and swapped and mask_lesion
    assert Q(energy, len(units)) == sum(w*w for w in center(x))
    # Inducing the order-four character modulo 5 to d=75 requires k=15,
    # which is not coprime to f and still masks the extra prime 3.
    table = {1: 0, 2: 1, 4: 2, 3: 3}
    for n in range(1, 151):
        direct = I[table[n % 5]] if gcd(n, 75) == 1 else (0, 0)
        factored = I[table[n % 5]] if gcd(n, 5) == gcd(n, 15) == 1 else (0, 0)
        assert direct == factored
    print('PASS ratio grouping, p|r deletion, both signs, principal cancellation and primitive-mask Parseval (d=15)')
    print('PASS induced character on a modulus with gcd(f,k)>1 (d=75, f=5, k=15)')
    print('PASS decisive lesions: subtraction sign, one-sign replacement, reversed character orientation, omitted k mask')


def endpoints_and_weights():
    def H(m, a, b):
        return a < m <= b

    for Y in (Q(70), Q(141, 2), Q(70)-Q(1, 10**20), Q(70)+Q(1, 10**20)):
        a, b = Y/2, Y
        a2, b2 = a//1+Q(1, 2), b//1+Q(1, 2)
        for m in range(32, 74):
            assert H(m, a, b) == H(m, a2, b2)
            assert min(abs(m-a2), abs(m-b2)) >= Q(1, 2)
    for edge in (Q(20), Q(20)-Q(1, 10**20), Q(20)+Q(1, 10**20), Q(41, 2)):
        assert sum(abs(m-edge) <= Q(1, 10**10) for m in range(19, 23)) <= 1
    assert not H(20, Q(20), Q(40)) and H(40, Q(20), Q(40))
    assert not H(40, Q(20), Q(40)-Q(1, 10**20))
    for d, r, Y, D, ud, ur in ((15, 17, 400, 12, Q(2, 7), Q(1, 5)), (19, 23, 501, 10, Q(1, 9), Q(-2, 7))):
        R = Q(Y, D)
        phi = sum(gcd(r, n) == 1 for n in range(r))
        u = ud+ur
        unexpanded = (1-Q(5, 3)*u)*(1+u)
        taper = 1-Q(2, 3)*ud-Q(2, 3)*ur-Q(5, 3)*ud**2-Q(10, 3)*ud*ur-Q(5, 3)*ur**2
        assert unexpanded == taper
        assert unexpanded*Q(Y, d*r*phi)*R == taper*Q(D, d)*R**2/(r*phi)
    # Compare e^{iv log(dr/Y) + it log(ps/(drT))} using integral
    # monomial powers on rational bases, independent of any log evaluation.
    p, s, d, r, Y, T = map(Q, (7, 31, 15, 17, 400, 1000))
    for t, v in ((2, 3), (-3, 2), (1, -2), (0, 5)):
        assert (d*r/Y)**v*(p*s/(d*r*T))**t == prod((p**t, s**t, d**(v-t), r**(v-t), Y**(-v), T**(-t)))
    print('PASS real/integer endpoint conventions, thin-strip counting, coefficient scaling, taper and log phases')


def budget(kind):
    y, x = Q(3, 5), Q(8, 5)
    # Power-normalized endpoints: logs are audited separately below.
    for p in (Q(3, 10), Q(1, 2)):
        d = (p+y)/2
        r, n = y-d, x-p
        assert r >= Q(1, 20) and n-y >= Q(1, 2)
        assert d/2-p <= -Q(1, 40)
        assert 2*d-n <= 0 and d-(p+r) == 0
        assert (n+p+r)-(y+r) == 1  # N*P*R/(Y*R)=T
        assert 4-x > 0             # at most one integer m in each strip
        assert 4-30+d+1 < -24      # aggregate Fourier truncation error
    def log_margins(B):
        C, H = B+12, 2*B+24
        J, K = H+2*B+20, H+B+12
        return (B+4+Q(9, 2)-C, B+4+Q(9-H, 2),
                B+Q(H+11, 2)-K, B+4+Q(H+6-J, 2))

    # These are affine in B; nonpositive intercepts and slopes verify
    # the inequalities for every B >= 0, not just the sampled B=0,1.
    for intercept, at_one in zip(log_margins(0), log_margins(1)):
        assert intercept <= 0 and at_one-intercept <= 0
    P, R, F = map(Q, (13, 17, 23))
    assert (F+P)*(F+R)/(F*P*R) == F/(P*R)+1/P+1/R+1/F
    print('PASS exact power bounds, target normalization, conductor expansion and high/low log budgets')

    # Outside witness: the additive sieve still has polynomial room,
    # but the high-conductor upper bound has already exhausted its saving.
    p, d = Q(2, 5), Q(51, 100)
    additive = 2*d-(x-p)
    conductor = 2*d-(p+y)
    assert additive == -Q(9, 50) and conductor == Q(1, 50)
    print(f'PASS outside-range control: exponent D²/N={additive}; D²/(PY)={conductor} (no saving from this bound)')
    if kind == '--require-inside':
        assert conductor <= 0, 'outside-range lesion rejected by high-conductor exponent'


if __name__ == '__main__':
    assert not sys.flags.optimize, 'run with assertions enabled'
    assert len(sys.argv) <= 2 and (len(sys.argv) == 1 or sys.argv[1] == '--require-inside')
    ratio_and_characters()
    endpoints_and_weights()
    budget(sys.argv[1] if len(sys.argv) > 1 else '')
    print('PASS finite controls complete; no analytic theorem proved by this program')
