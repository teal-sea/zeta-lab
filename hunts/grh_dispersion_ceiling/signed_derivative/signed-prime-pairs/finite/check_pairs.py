"""Independent tiny prime-pair replay, literal Gauss oracle, and adverse fixtures."""
import math

import numpy as np
import prime_pairs as production
from check import direct_gauss, factors


def prime(n):
    return n >= 2 and all(n%d for d in range(2, math.isqrt(n)+1))


def close(a, b):
    assert math.isclose(a, b, abs_tol=2e-10, rel_tol=2e-12), (a, b)
    return abs(a-b)


def coefficient(t, p, s):
    """Literal divisors, standalone log gate and separate convolution supports."""
    m = p*s
    ell = math.log(t/math.tau)
    divs = [x for x in range(1, m+1) if m % x == 0]
    log_divs = [x for x in divs if x**20 > t**13]
    # Lambda(a) is nonzero only on a prime power, and log(1)=0.
    lambdas = [(a, math.log(fs[0])) for a in divs if (fs := factors(a)) and a > 1 and len(set(fs)) == 1]
    m1 = math.fsum(lam*math.log(b) for a, lam in lambdas for b in log_divs if a*b == m)
    m2_rows = [(a, b, c) for a, _ in lambdas for b in divs if b > 1
               for c in divs if c > 1 and m % (a*b*c) == 0]
    assert not m2_rows
    return -ell*m1, len(log_divs), m1


def reference(t, q):
    lo_real, hi_real = q*t/math.tau, q*t/math.pi
    assert min(abs(x-round(x)) for x in (lo_real, hi_real)) > 1e-8
    lo, hi = math.floor(lo_real)+1, math.floor(hi_real)
    limit = t**0.65
    ps = [p for p in range(2, math.isqrt(t)+1) if p**10 > t**3 and prime(p)]
    units = [u for u in range(q) if math.gcd(q, u) == 1]
    q_divs = [d for d in range(2, q+1) if q%d == 0]
    local = []
    census = dict.fromkeys(production.COUNT_NAMES, 0)
    for p in ps:
        for m in range(lo, hi+1):
            if m%p or not prime(s := m//p):
                continue
            census['prime_in_window'] += 1
            if s <= limit:
                census['rejected_s_cut'] += 1
                continue
            if s <= p:
                census['rejected_order_after_cut'] += 1
                continue
            if math.gcd(m, q) != 1:
                census['rejected_nonunit_after_cuts'] += 1
                continue
            census['eligible'] += 1
            signed, _, _ = coefficient(t, p, s)
            close(signed, -math.log(t/math.tau)*math.log(p)*math.log(s))
            assert signed < 0
            # Independent taper expression, as in the direct prior oracle.
            v = math.log(t**0.6/q) / math.log(t**0.6)
            b = (-1)**len(factors(q))*(v + 0.6*v*(1-v))
            values = np.zeros((4, len(units)))
            # Independently determine the divisor CRT phase by finding the
            # unique x mod q with x=1 mod d and x=0 mod r.
            for d in q_divs:
                r = q//d
                x = next(i for i in range(0, q, r) if i%d == 1)
                phi_d = sum(math.gcd(a,d) == 1 for a in range(d))
                phi_r = sum(math.gcd(a,r) == 1 for a in range(r))
                mean = (-1)**len(factors(d))/phi_d
                if d*d <= t**0.6:
                    j = 1
                elif d*d <= p*t**0.6:
                    j = 2
                else:
                    j = 3
                for i, u in enumerate(units):
                    values[j, i] += (math.cos(math.tau*((u*m*x)%q)/q)-mean)/phi_r
            for i, u in enumerate(units):
                k = direct_gauss(q, u*m).real/len(units)
                close(k, math.fsum(values[1:, i]))
                values[0, i] = k
            local.append((b*signed/q)*values)
    return census, np.stack(local) if local else np.zeros((0, 4, len(units)))


def fixture_weight(t, q, p, s):
    m = p*s
    assert all(map(prime, (p, s))) and (2*q)**5 > t**3 >= q**5
    assert t**3 < p**10 and p*p <= t and s**20 > t**13 and p < s
    assert q*t/math.tau < m <= q*t/math.pi
    coeff, _, _ = coefficient(t, p, s)
    w = production.prior.bweight(q, t, production.prior.factor(q))/q
    return m, coeff, w


def lesions():
    t, q, p, s = 32, 7, 3, 13
    m, coeff, w = fixture_weight(t, q, p, s)
    assert math.gcd(m,q) == 1 and w < 0
    _, _, terms, oracle, _, _ = production.kernels(q, production.prior.factor(q))
    actual = coeff*w*terms[:, m%q].sum()
    wrong = coeff*w*terms[:, pow(m,-1,q)].sum()
    close(actual, coeff*w*direct_gauss(q, m).real/(q-1))
    close(wrong, coeff*w*direct_gauss(q, m, wrong=True).real/(q-1))
    assert actual < 0 and abs(wrong-actual) > 0.01
    production.prior.emit(dict(kind='wrong_gauss_fixture', T=t, q=q, p=p, s=s, m=m,
                               coefficient=coeff, b_over_q=w, actual=float(actual), wrong=float(wrong),
                               delta=float(wrong-actual)))
    signed_b, absolute_b = float(actual), float(coeff*abs(w)*oracle[m%q])
    close(signed_b, -absolute_b)
    assert signed_b < 0 < absolute_b
    t, q, p, s = 128, 15, 7, 47
    m, coeff, w = fixture_weight(t, q, p, s)
    assert math.gcd(m,q) == 1 and w > 0
    _, _, terms, oracle, _, _ = production.kernels(q, production.prior.factor(q))
    actual = coeff*w*terms[:, m%q].sum()
    close(actual, coeff*w*direct_gauss(q, m).real/8)
    assert abs(actual) > 1e-4
    production.prior.emit(dict(kind='absolute_b_fixture', T=32, q=7, p=3, s=13,
                               actual=signed_b, wrong=absolute_b,
                               positive_b_example=dict(T=t, q=q, p=p, s=s, actual=float(actual))))
    # Avoid a remaining local factor at 2 or a purely imaginary one at 3.
    t, q, p, s = 512, 35, 7, 419
    m, coeff, w = fixture_weight(t, q, p, s)
    assert math.gcd(m,q) != 1
    bad_kernel = 0.0
    for d, phi_d in production.prior.divisors_with_phi(production.prior.factor(q)):
        if d > 1:
            r = q//d
            phi_r = sum(math.gcd(a,r) == 1 for a in range(r))
            bad_kernel += (math.cos(math.tau*(m*pow(r,-1,d)%d)/d)-(-1)**len(factors(d))/phi_d)/phi_r
    bad = coeff*w*bad_kernel
    production.prior.emit(dict(kind='omitted_unit_fixture', T=t, q=q, p=p, s=s, m=m, actual=0.0, wrong=bad))
    assert abs(bad) > 0.01 and direct_gauss(q, m) == 0
    t, q, p, s = 32, 6, 5, 7
    m = p*s
    assert t**3 < p**10 and p*p <= t and p < s and math.gcd(m,q) == 1
    assert q*t/math.tau < m <= q*t/math.pi and s**20 < t**13
    cut, _, _ = coefficient(t,p,s)
    uncut = -2*math.log(t/math.tau)*math.log(p)*math.log(s)
    assert cut == 0 and uncut < -1
    production.prior.emit(dict(kind='standalone_cut_fixture', T=t, q=q, p=p, s=s, m=m,
                               actual_coefficient=cut, uncut_coefficient=uncut))
    assert production.divisor_bin(1024, 13, 31) == 2
    assert production.divisor_bin(1024, 17, 31) == 1
    assert production.divisor_bin(1024, 4, 8) == 0
    assert production.divisor_bin(1024, 4, 16) == 1
    assert production.floor_power(32, 3, 5) == 8
    assert production.floor_power(1024, 3, 10) == 8
    try:
        production.prior.compute(4097)
    except ValueError as exc:
        production.prior.emit(dict(kind='old_guard', message=str(exc), attempted_T=4097))
    else:
        raise AssertionError('Previous maximum was not enforced')


def main():
    largest = 0.0
    n_pairs = n_q = n_rotated_sums = 0
    for t in (32, 64, 128):
        _, rows = production.compute(t)
        q_expected = [q for q in range(2, t) if (2*q)**5 > t**3 >= q**5
                      and len(factors(q)) == len(set(factors(q)))]
        assert [row['q'] for row in rows] == q_expected
        for row in rows:
            q = row['q']
            counts, a = reference(t, q)
            assert counts == row['counts'], (t, q, counts, row['counts'])
            assert (row['m_lo'], row['m_hi']) == (math.floor(q*t/math.tau)+1, math.floor(q*t/math.pi))
            assert a.shape[2] == row['phi_q']
            n_pairs += a.shape[0]
            n_q += 1
            for key, block in zip(production.NAMES, a.transpose(1, 0, 2)):
                r = row['parts'][key]
                largest = max(largest, close(r['abs_pair'], np.abs(block[:, 0]).sum()),
                              close(r['signed'], block[:, 0].sum()))
                for x,y in zip(r['rotations'], block.sum(axis=0), strict=True):
                    largest = max(largest, close(x,y))
                    n_rotated_sums += 1
    lesions()
    production.prior.emit(dict(kind='pass', tiny_heights=[32,64,128], tested_pairs=n_pairs,
                               tested_q=n_q, tested_rotated_sums=n_rotated_sums, max_abs_error=largest))


if __name__ == '__main__':
    main()
