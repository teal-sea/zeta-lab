"""Independent small oracle: literal characters, Gauss sums and ordered products."""
import cmath
from fractions import Fraction
from functools import lru_cache
import math as m

ATOL = 2e-10
RTOL = 2e-12


def require_close(a, b, label, rtol=RTOL):
    threshold = ATOL + rtol * max(abs(a), abs(b))
    assert abs(a - b) <= threshold, (label, a, b, threshold)
    return abs(a - b)


@lru_cache(None)
def primitive_characters(q):
    units = [a for a in range(q) if m.gcd(a, q) == 1]
    # Extend all characters one cyclic quotient at a time, independently of CRT.
    identity = 1 % q
    chars = [{identity: 1 + 0j}]
    subgroup = {identity}
    for g in units:
        if g in subgroup:
            continue
        powers = [identity]
        while (next_power := powers[-1] * g % q) not in subgroup:
            powers.append(next_power)
        n = len(powers)
        chars = [
            {a * v % q: z * root**j
             for a, z in chi.items() for j, v in enumerate(powers)}
            for chi in chars
            for k in range(n)
            for root in [cmath.exp(1j * (cmath.phase(chi[next_power]) + m.tau*k) / n)]
        ]
        subgroup = set(chars[0])
    assert len(chars) == len(units)
    # A character factors through d iff it is trivial on the reduction kernel.
    proper = [d for d in range(1, q) if q % d == 0]
    primitive = [chi for chi in chars if not any(
        all(abs(chi[a] - 1) < ATOL for a in units if a % d == 1 % d)
        for d in proper)]
    out = []
    for chi in primitive:
        gauss_conj = sum(z.conjugate() * cmath.exp(1j*m.tau*a/q) for a, z in chi.items())
        gauss_plain = sum(z * cmath.exp(1j*m.tau*a/q) for a, z in chi.items())
        out.append((chi, gauss_conj * chi[-1 % q], gauss_plain * chi[-1 % q]))
    return out


def direct_gauss(q, n, wrong=False):
    return sum((row[2 if wrong else 1] * row[0].get(n % q, 0j)
                for row in primitive_characters(q)), 0j)


@lru_cache(None)
def factors(n):
    result = []
    for p in range(2, n + 1):
        while n % p == 0:
            result.append(p)
            n //= p
        if n == 1:
            break
    return tuple(result)


@lru_cache(None)
def slow_b(t, k):
    pf = factors(k)
    if k**5 > t**3 or len(pf) != len(set(pf)):
        return 0.0
    x = m.log(t**(3/5)/k) / m.log(t**(3/5))
    return (-1)**len(pf) * (x + (3/5)*x*(1-x))


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n+1) if n % d == 0)


@lru_cache(None)
def slow_coeff(t, n):
    a1, a2 = [], []
    for a in divisors(n):
        primes = set(factors(a))
        if len(primes) != 1:
            continue
        lam = m.log(next(iter(primes)))
        a1.append(lam * m.log(n//a))
        for k in divisors(n//a):
            if not (b := slow_b(t, k)):
                continue
            residual = n//(a*k)
            a2.extend(-lam*m.log(r)*m.log(residual//r)*b for r in divisors(residual))
    return m.fsum(a1), m.fsum(a2)


def direct_height(t):
    c, ell = 225/256, m.log(t/m.tau)
    totals = {}
    for q in range(1, int(t**(3/5))+1):
        pf = factors(q)
        if (2*q)**5 <= t**3 or len(pf) != len(set(pf)):
            continue
        units = sum(m.gcd(q, r) == 1 for r in range(q))
        w = slow_b(t, q)/(q*units)
        cols = [[] for _ in range(3)]
        for n in range(1, int(t*q/m.pi)+1):
            if not t*q/m.tau < n:
                continue
            a1, a2 = slow_coeff(t, n)
            k = w*direct_gauss(q, n).real
            x, y = c*a2, ell*a1
            for col, value in zip(cols, (x*k, y*k, (x-y)*k)):
                col.append(value)
        sums = [m.fsum(col) for col in cols]
        totals[q] = (*sums, m.fsum(abs(z) for z in cols[2]))
    return totals


def main():
    import diagnostic as d
    largest = {'gauss': 0.0, 'coefficients': 0.0, 'height': 0.0}
    gauss_cases = 0
    nonunit_cases = 0
    coefficient_cases = 0
    height_q_cases = 0
    best_wrong = (0.0, None)
    for q in (1, 2, 3, 5, 6, 7, 10, 15, 21, 30, 35):
        good, changed = d.complex_projected_kernel(q), d.complex_projected_kernel(q, wrong=True)
        full_real, top, proper, _, bad_real = d.kernel_tables(q)
        per_q = {'q': q, 'primitive': len(primitive_characters(q)), 'max_error': 0.0}
        for n in range(q):
            exact, wrong = direct_gauss(q, n), direct_gauss(q, n, wrong=True)
            local = max(require_close(good[n], exact, ('gauss', q, n), 0),
                        require_close(changed[n], wrong, ('wrong', q, n), 0),
                        require_close(full_real[n], exact.real, ('production', q, n), 0),
                        require_close(bad_real[n], wrong.real, ('production_wrong', q, n), 0),
                        require_close(top[n]+proper[n], exact.real, ('split', q, n), 0))
            gauss_cases += 1
            if m.gcd(n, q) != 1:
                assert full_real[n] == 0 and bad_real[n] == 0
                nonunit_cases += 1
            per_q['max_error'] = max(per_q['max_error'], local)
            if (gap := abs(wrong.real-exact.real)) > best_wrong[0]:
                best_wrong = (gap, (q, n, exact.real, wrong.real))
        largest['gauss'] = max(largest['gauss'], per_q['max_error'])
        print('gauss', per_q)
    assert best_wrong[0] > ATOL
    assert d.conductor_band(32) == (5, 8)
    assert d.conductor_band(243) == (14, 27)
    assert d.window(6, 20) == (20, 38)
    assert d.window(122, 1024) == (19883, 39765)
    # Machin's formula and the alternating-series bracket, all rational.
    def atan_partial(inv, n):
        return sum(Fraction((-1)**k, (2*k+1)*inv**(2*k+1)) for k in range(n))
    p_lo = 16*atan_partial(5, 40)-4*atan_partial(239, 41)
    p_hi = 16*atan_partial(5, 41)-4*atan_partial(239, 40)
    assert Fraction(d.PI_LO, d.PI_SCALE) < p_lo < p_hi < Fraction(d.PI_HI, d.PI_SCALE)
    print('PASS exact pi bracket and integer endpoints')
    mutant_gaps = dict.fromkeys(('changed_sign', 'no_proper', 'no_unit_indicator', 'wrong_gauss'), 0.0)
    for t in (20, 32, 64):
        summary, rows = d.compute(t)
        a1, a2 = d.coefficients(t, summary['max_m'])
        for n in range(1, summary['max_m']+1):
            for fast, slow in zip((a1[n], a2[n]), slow_coeff(t, n)):
                largest['coefficients'] = max(largest['coefficients'], require_close(fast, slow, (t, n)))
                coefficient_cases += 1
        for p in (2, 3, 5, 7):
            if p*p <= summary['max_m']:
                require_close(a1[p*p], m.log(p)**2, (t, 'p^2 a1', p))
                assert a2[p*p] == 0
        expected = direct_height(t)
        assert [row['q'] for row in rows] == list(expected)
        for row in rows:
            q = row['q']
            for key, slow in zip(('cM2', 'LM1', 'signed', 'abs_m'), expected[q]):
                fast = row['parts']['full'][key]
                largest['height'] = max(largest['height'], require_close(fast, slow, (t, q, key)))
            height_q_cases += 1
        total = summary['groups']['all']['full']; signed = total['signed']
        ref = m.fsum(values[2] for values in expected.values())
        require_close(signed, ref, ('total', t))
        print('tiny', t, 'direct', ref, 'production', signed, 'controls', summary['controls'])
        for kind, got in summary['controls'].items():
            mutant_gaps[kind] = max(mutant_gaps[kind], abs(got-signed))
    assert all(v > ATOL for v in mutant_gaps.values()), mutant_gaps
    print('PASS', dict(absolute_tolerance=ATOL, relative_tolerance=RTOL, max_errors=largest,
                       worst_wrong_convention=best_wrong, gauss_residues=gauss_cases,
                       nonunits=nonunit_cases, coefficient_values=coefficient_cases,
                       conductor_windows=height_q_cases, mutation_gaps=mutant_gaps))


if __name__ == '__main__':
    main()
