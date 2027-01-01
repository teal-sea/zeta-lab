"""Finite top-conductor derivative moment with signed, matched terms."""
import argparse
import json
import math
import os
import resource
import sys
import time

import numpy as np

C = 225/256
PI_LO = 314159265358979323846264338327950288419716939937510
PI_SCALE = 10**50
PI_HI = PI_LO + 1
FIELDS = ('cM2', 'LM1', 'signed', 'abs_m', 'abs_cM2_m', 'abs_LM1_m',
          'square_cM2', 'square_LM1', 'cross', 'square_signed')
PARTS = ('full', 'top', 'proper')


def conductor_band(t):
    """Integer endpoints inclusive; left real endpoint is strict."""
    cube = t**3
    yfloor = int(t**0.6)
    while (yfloor+1)**5 <= cube:
        yfloor += 1
    while yfloor**5 > cube:
        yfloor -= 1
    return yfloor//2+1, yfloor


def window(q, t):
    """Integral bounds for q*T/(2*pi) < m <= q*T/pi; refuse uncertain floors."""
    def floor_bound(multiplier):
        num = q*t*PI_SCALE
        lo = num//(multiplier*PI_HI)
        hi = num//(multiplier*PI_LO)
        assert lo == hi, ('pi bracket does not determine floor', q, t, multiplier)
        return lo
    return floor_bound(2)+1, floor_bound(1)


def factor(n):
    primes = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            primes.append(p)
            n //= p
            if n % p == 0:
                return None
        p += 1
    if n > 1:
        primes.append(n)
    return tuple(primes)


def prime_list(n):
    is_prime = np.ones(n+1, dtype=bool)
    is_prime[:2] = False
    for p in range(2, math.isqrt(n)+1):
        if is_prime[p]:
            is_prime[p*p::p] = False
    return np.flatnonzero(is_prime).tolist()


def bweight(k, t, primes):
    if primes is None or k**5 >= t**3:
        return 0.0
    u = math.log(k)/math.log(t)
    return (-1)**len(primes)*(1-u/0.6)*(1+u)


def coefficients(t, n):
    """Product convolutions on multiples. Use symmetry only in log*log."""
    logs = np.log(np.maximum(1, np.arange(n+1)))
    a1, loglog, base, a2 = (np.zeros(n+1) for _ in range(4))
    for i in range(2, math.isqrt(n)+1):
        loglog[i*i] += logs[i]**2
        loglog[i*(i+1)::i] += (2*logs[i])*logs[i+1:n//i+1]
    for p in prime_list(n//2):
        power = p
        while power <= n//2:
            lp = logs[p]
            a1[2*power::power] += lp*logs[2:n//power+1]
            if 4*power <= n:
                base[4*power::power] -= lp*loglog[4:n//power+1]
            power *= p
    for k in range(1, min(n, conductor_band(t)[1])+1):
        b = bweight(k, t, factor(k))
        if b:
            a2[k::k] += b*base[1:n//k+1]
    return a1, a2


def divisors_with_phi(primes):
    pairs = [(1, 1)]
    for p in primes:
        pairs += [(d*p, phi*(p-1)) for d, phi in pairs]
    return pairs


def phase_indices(q, d, r):
    if d == 1:
        return np.zeros_like(r)
    return (r*pow(q//d, -1, d)) % d


def complex_projected_kernel(q, wrong=False):
    primes = factor(q)
    assert primes is not None, q
    r = np.arange(q, dtype=np.int64)
    units = np.gcd(r, q) == 1
    if wrong:
        r = np.array([pow(int(a), -1, q) if ok else 0 for a, ok in zip(r, units)])
    result = np.zeros(q, dtype=np.complex128)
    for d, phi in divisors_with_phi(primes):
        result += phi*np.exp(-1j*math.tau*phase_indices(q, d, r)/d)
    return np.where(units, result, 0)


def kernel_tables(q):
    primes = factor(q)
    assert primes is not None, q
    r = np.arange(q, dtype=np.int64)
    units = np.gcd(r, q) == 1
    proper_raw = np.zeros(q)
    for d, phi in divisors_with_phi(primes):
        term = phi*np.cos(math.tau*phase_indices(q, d, r)/d)
        if d == q:
            top_raw = term
        else:
            proper_raw += term
    no_unit_indicator = top_raw+proper_raw
    top = np.where(units, top_raw, 0)
    proper = np.where(units, proper_raw, 0)
    if q % 2 == 0:
        # Every even d term is the negative of its d/2 partner on units.
        assert np.max(np.abs((top+proper))) <= 2e-12*q
        proper = -top
    full = top+proper
    wrong = np.zeros(q)
    for a in np.flatnonzero(units):
        wrong[a] = full[pow(int(a), -1, q)]
    return full, top, proper, no_unit_indicator, wrong


def part_metrics(x, y, z, k):
    """x = c*a2, y = L*a1, z = x-y; k includes the outer weight."""
    lhs, rhs, net = x*k, y*k, z*k
    cols = (lhs, rhs, net, np.abs(net), np.abs(lhs), np.abs(rhs),
            lhs*lhs, rhs*rhs, lhs*rhs, net*net)
    out = {key: float(np.sum(col, dtype=np.float64)) for key, col in zip(FIELDS, cols)}
    scale = out['abs_cM2_m'] + out['abs_LM1_m']
    assert abs(out['signed']-(out['cM2']-out['LM1'])) <= 2e-12*scale
    scale2 = out['square_cM2'] + out['square_LM1']
    assert abs(out['square_signed']-(scale2-2*out['cross'])) <= 2e-12*scale2
    return out


def ratio(n, d):
    return n/d if d else None


def aggregate(rows, part, scale, price):
    vals = [row['parts'][part] for row in rows]
    result = {key: math.fsum(v[key] for v in vals) for key in FIELDS}
    signed = result['signed']
    abs_q = math.fsum(abs(v['signed']) for v in vals)
    abs_m = result['abs_m']
    triangle_q = math.fsum(abs(v['cM2']) + abs(v['LM1']) for v in vals)
    triangle_m = result['abs_cM2_m'] + result['abs_LM1_m']
    result.update(
        q_count=len(vals), positive_q=sum(v['signed'] > 0 for v in vals),
        negative_q=sum(v['signed'] < 0 for v in vals), zero_q=sum(v['signed'] == 0 for v in vals),
        sign=(signed > 0) - (signed < 0), abs_q=abs_q, triangle_q=triangle_q, triangle_m=triangle_m,
        abs_signed_over_abs_q=ratio(abs(signed), abs_q), abs_signed_over_abs_m=ratio(abs(signed), abs_m),
        abs_signed_over_moment_totals=ratio(abs(signed), abs(result['cM2']) + abs(result['LM1'])),
        abs_q_over_triangle_q=ratio(abs_q, triangle_q), abs_m_over_triangle_m=ratio(abs_m, triangle_m),
        negative_part=max(-signed, 0), normalized=signed/scale, price=signed*price,
        negative_part_normalized=max(-signed, 0)/scale, negative_part_price=max(-signed, 0)*price)
    assert abs_q <= abs_m*(1+2e-12) and abs_m <= triangle_m*(1+2e-12)
    return result


def compute(t):
    if not 7 <= t <= 4096:
        raise ValueError('The bounded implementation accepts integer heights 7 through 4096.')
    ell = math.log(t/math.tau)
    scale = t*ell**3
    price = 2*C/(t*ell/math.tau * ell**2)
    qlo, qhi = conductor_band(t)
    max_m = window(qhi, t)[1]
    a1, a2 = coefficients(t, max_m)
    rows = []
    for q in range(qlo, qhi+1):
        primes = factor(q)
        if primes is None:
            continue
        phi = math.prod(p-1 for p in primes)
        b = bweight(q, t, primes)
        weight = b/(q*phi)
        lo, hi = window(q, t)
        m = np.arange(lo, hi+1, dtype=np.int64)
        residues = m % q
        x = C*a2[lo:hi+1]
        y = ell*a1[lo:hi+1]
        z = x-y
        full, top, proper, no_unit, wrong = kernel_tables(q)
        kws = [weight*k[residues] for k in (full, top, proper)]
        parts = {key: part_metrics(x, y, z, k) for key, k in zip(PARTS, kws)}
        controls = dict(changed_sign=float(np.sum((x+y)*kws[0])), no_proper=parts['top']['signed'],
                        no_unit_indicator=float(np.sum(z*weight*no_unit[residues])),
                        wrong_gauss=float(np.sum(z*weight*wrong[residues])))
        bound = 2e-12*sum(parts[p][f] for p in ('top', 'proper') for f in ('abs_cM2_m', 'abs_LM1_m'))
        for key in ('cM2', 'LM1', 'signed'):
            assert abs(parts['full'][key]-math.fsum(parts[p][key] for p in ('top', 'proper'))) <= bound
        rows.append(dict(q=q, primes=primes, phi=phi, b=b, weight=weight, m_lo=lo, m_hi=hi,
                         semiprime=len(primes)==2, parts=parts, controls=controls))
    categories = {'all': rows, 'semiprime': [r for r in rows if r['semiprime']],
                  'rest': [r for r in rows if not r['semiprime']]}
    groups = {name: {p: aggregate(sub, p, scale, price) for p in PARTS}
              for name, sub in categories.items()}
    controls = {key: math.fsum(row['controls'][key] for row in rows)
                for key in ('changed_sign', 'no_proper', 'no_unit_indicator', 'wrong_gauss')}
    total = groups['all']['full']
    assert abs(controls['changed_sign'] - (total['cM2']+total['LM1'])) <= 2e-12*total['triangle_m']
    assert abs(total['price'] - 4*math.pi*C*total['normalized']) <= 2e-12*abs(total['price'])
    return dict(T=t, L=ell, c=C, y=t**0.6, q_lo=qlo, q_hi=qhi, max_m=max_m,
                m_pairs=sum(row['m_hi']-row['m_lo']+1 for row in rows), TL3=scale,
                price_factor=price, groups=groups, controls=controls), rows


def emit(record):
    print(json.dumps(record, sort_keys=True, allow_nan=False, separators=(',', ':')))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('T', type=int)
    args = parser.parse_args()
    start = time.monotonic()
    emit(dict(kind='start', python=sys.version.split()[0], numpy=np.__version__,
              affinity=sorted(os.sched_getaffinity(0)), address_space=resource.getrlimit(resource.RLIMIT_AS), T=args.T))
    summary, rows = compute(args.T)
    for row in rows:
        emit(dict(kind='q', T=args.T, **row))
    emit(dict(kind='summary', **summary))
    emit(dict(kind='end', T=args.T, elapsed_seconds=time.monotonic()-start,
              peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))


if __name__ == '__main__':
    main()
