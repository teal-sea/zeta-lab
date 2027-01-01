"""Finite standalone-cut signed prime pairs and exhaustive unit rotation."""
import argparse
from bisect import bisect_left, bisect_right
import hashlib
import math
import os
from pathlib import Path
import resource
import sys
import time

import numpy as np

PRIOR = Path(__file__).resolve().parents[2] / 'derivative-gain' / 'finite'
sys.path.insert(0, str(PRIOR))
import diagnostic as prior

NAMES = ('full', 'small', 'transition', 'large')
SIGN_TOL = 1e-12
KERNEL_TOL = 2e-13
COUNT_NAMES = ('prime_in_window', 'rejected_s_cut', 'rejected_order_after_cut',
               'rejected_nonunit_after_cuts', 'eligible')


def floor_power(t, a, b):
    """floor(t**(a/b)) by integer comparisons, no floating point."""
    target = t**a
    low, high = 0, t + 1
    while high - low > 1:
        mid = (low + high)//2
        if mid**b <= target:
            low = mid
        else:
            high = mid
    return low


def divisor_bin(t, p, d):
    d10, t3 = d**10, t**3
    if d10 <= t3:
        return 0
    return 1 if d10 <= p**5*t3 else 2


def kernels(q, factors):
    """Direct weighted, centered divisor terms; independent primitive CRT oracle."""
    units = np.array([a for a in range(q) if math.gcd(a, q) == 1], dtype=np.int64)
    divisors = sorted(prior.divisors_with_phi(factors))
    terms = np.zeros((len(divisors), q), dtype=np.float64)
    for i, (d, phi_d) in enumerate(divisors):
        if d == 1:
            continue
        r = q//d
        phi_r = math.prod(f-1 for f in factors if r % f == 0)
        mu_d = (-1)**sum(d % f == 0 for f in factors)
        idx = (units*pow(r, -1, d)) % d
        terms[i, units] = (np.cos(math.tau*idx/d) - mu_d/phi_d)/phi_r
    # Expanding the independent prime factors gives the uncentered divisor
    # sum divided by phi(q). The discarded constant is sum(mu(d))/phi(q)=0.
    prod = np.ones(len(units), dtype=np.complex128)
    for f in factors:
        idx = (units*pow(q//f, -1, f)) % f
        local = np.zeros_like(prod) if f == 2 else np.exp(1j*math.tau*idx/f) + 1/(f-1)
        prod *= local
    oracle = np.zeros(q)
    oracle[units] = prod.real
    discrepancy = float(np.max(np.abs(terms[:, units].sum(axis=0) - prod.real)))
    mean_error = float(np.max(np.abs(terms[:, units].mean(axis=1))))
    assert discrepancy < KERNEL_TOL and mean_error < KERNEL_TOL, (q, discrepancy, mean_error)
    return units, [d for d, _ in divisors], terms, oracle, discrepancy, mean_error


def pair_metrics(values, active_count):
    signed = float(np.sum(values))
    return dict(signed=signed, abs_pair=float(np.sum(np.abs(values))), active_pair=active_count,
                positive_pair=int(np.count_nonzero(values > SIGN_TOL)),
                negative_pair=int(np.count_nonzero(values < -SIGN_TOL)),
                zero_pair=int(np.count_nonzero(np.abs(values) <= SIGN_TOL)))


def sign(x):
    return int(x > SIGN_TOL) - int(x < -SIGN_TOL)


def flips(values):
    signs = [s for x in values if (s := sign(x))]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def combine(records):
    keys = ('signed', 'abs_pair', 'active_pair', 'positive_pair', 'negative_pair', 'zero_pair')
    return {k: (math.fsum(r[k] for r in records) if k in keys[:2] else sum(r[k] for r in records))
            for k in keys}


def one_q(t, q, factors, ps, sieve, s_floor, ell):
    lo, hi = prior.window(q, t)
    b = prior.bweight(q, t, factors)
    units, divisors, terms, oracle, kernel_error, divisor_mean_error = kernels(q, factors)
    n = len(units)
    rotation_idx = (units[:, None] * units[None, :]) % q
    buckets = {}
    metrics = {k: [] for k in NAMES}
    counts = dict.fromkeys(COUNT_NAMES, 0)
    pair_hash = hashlib.sha256()
    v = np.zeros(q, dtype=np.int64)
    max_pair_kernel_error = 0.0
    for p in ps:
        i = bisect_left(sieve, (lo+p-1)//p)
        j = bisect_right(sieve, hi//p)
        if j <= i:
            continue
        counts['prime_in_window'] += j-i
        k = bisect_right(sieve, s_floor, i, j)
        counts['rejected_s_cut'] += k-i
        i = bisect_right(sieve, p, k, j)
        counts['rejected_order_after_cut'] += i-k
        if i >= j:
            continue
        s = np.asarray(sieve[i:j], dtype=np.int64)
        m = p*s
        assert lo <= int(m[0]) <= int(m[-1]) <= hi
        assert int(s[0])**20 > t**13 and p < int(s[0]) and p**20 <= t**13
        unit_mask = np.gcd(m, q) == 1
        counts['rejected_nonunit_after_cuts'] += len(s)-int(unit_mask.sum())
        s, m = s[unit_mask], m[unit_mask]
        if not len(s):
            continue
        counts['eligible'] += len(s)
        residues = m % q
        v += np.bincount(residues, minlength=q)
        pair_hash.update(np.column_stack((np.full(len(s), p), s)).astype('<i8').tobytes())
        coefficients = -ell*math.log(p)*np.log(s)
        assert np.all(coefficients < 0)
        weights = (b/q)*coefficients
        pattern = tuple(divisor_bin(t, p, d) for d in divisors)
        if pattern not in buckets:
            base = np.array([terms[np.array(pattern) == sector].sum(axis=0) for sector in range(3)])
            buckets[pattern] = (base, np.zeros(q))
        base, weights_by_residue = buckets[pattern]
        weights_by_residue += np.bincount(residues, weights=weights, minlength=q)
        # Sum the divisor pieces before taking each pair's absolute value.
        observed_by_bin = base[:, residues]
        observed = observed_by_bin.sum(axis=0)
        error = float(np.max(np.abs(observed - oracle[residues])))
        max_pair_kernel_error = max(max_pair_kernel_error, error)
        assert error < KERNEL_TOL, (q, p, error)
        if q % 2 == 0:
            observed = np.zeros_like(observed)
        metrics['full'].append(pair_metrics(weights*observed, len(s)))
        for sector, key in enumerate(NAMES[1:]):
            active = any(d != 1 and c == sector for d, c in zip(divisors, pattern))
            metrics[key].append(pair_metrics(weights*observed_by_bin[sector], len(s) if active else 0))
    assert counts['prime_in_window'] == sum(counts[k] for k in COUNT_NAMES[1:])
    assert counts['eligible'] == int(v.sum())
    scores = {key: combine(vals) for key, vals in metrics.items()}
    rotations_by_bin = np.zeros((3, n))
    for base, weights_by_residue in buckets.values():
        # Each row of rotation_idx permutes the same unit domain. A single
        # multiplier acts on all p classes, so their correlations survive.
        rotations_by_bin += base[:, rotation_idx] @ weights_by_residue[units]
    rotations_full = rotations_by_bin.sum(axis=0)
    full_rotation_residual = float(np.max(np.abs(rotations_full))) if q % 2 == 0 else None
    if q % 2 == 0:
        assert full_rotation_residual <= 2e-12*(1+max(scores[k]['abs_pair'] for k in NAMES))
        rotations_full[:] = 0.0
    rotations = dict(zip(NAMES, np.vstack((rotations_full, rotations_by_bin))))
    for key, a in rotations.items():
        obs = scores[key]['signed']
        mean = float(np.mean(a))
        tol = 2e-12*(1+scores[key]['abs_pair']+np.max(np.abs(a)))
        assert abs(float(a[0])-obs) <= tol and abs(mean) <= tol, (q, key, obs, a[0], mean)
        scores[key].update(control_mean=mean, control_variance=float(np.mean((a-mean)**2)),
                           rotations=a.tolist())
    return dict(q=q, factors=factors, phi_q=n, b=b, m_lo=lo, m_hi=hi, counts=counts,
                eligible_pairs_sha256=pair_hash.hexdigest(), unit_hist=v[units].tolist(),
                kernel_error=kernel_error, max_pair_kernel_error=max_pair_kernel_error,
                divisor_mean_error=divisor_mean_error, even_rotation_residual=full_rotation_residual,
                parts=scores)


def aggregate(rows, key, norm):
    out = combine([r['parts'][key] for r in rows])
    vals = [r['parts'][key]['signed'] for r in rows]
    abs_q = math.fsum(map(abs, vals))
    variance = math.fsum(r['parts'][key]['control_variance'] for r in rows)
    mean = math.fsum(r['parts'][key]['control_mean'] for r in rows)
    rms = math.sqrt(variance)
    signed = out['signed']
    assert abs(signed) <= abs_q*(1+2e-12) and abs_q <= out['abs_pair']*(1+2e-12)
    out.update(abs_q=abs_q, q_count=len(rows), positive_q=sum(sign(x) == 1 for x in vals),
               negative_q=sum(sign(x) == -1 for x in vals), zero_q=sum(sign(x) == 0 for x in vals),
               q_sign_changes=flips(vals), sign=sign(signed), normalized=signed/norm,
               abs_q_normalized=abs_q/norm, abs_pair_normalized=out['abs_pair']/norm,
               negative_part_normalized=max(-signed, 0)/norm, price=4*math.pi*prior.C*signed/norm,
               abs_signed_over_abs_pair=prior.ratio(abs(signed), out['abs_pair']),
               abs_signed_over_abs_q=prior.ratio(abs(signed), abs_q),
               control_mean=mean, control_rms=rms, control_rms_normalized=rms/norm,
               centered_observed_over_rms=prior.ratio(signed-mean, rms))
    return out


def compute(t, emit=lambda row: None):
    if not 7 <= t <= 16384:
        raise ValueError('The prime-pair evaluator accepts integer heights 7 through 16384.')
    ell = math.log(t/math.tau)
    norm = t*ell**3
    qlo, qhi = prior.conductor_band(t)
    pmin, pmax = floor_power(t, 3, 10)+1, math.isqrt(t)
    s_floor = floor_power(t, 13, 20)
    # Only primes through the possible larger factor, never through m.
    max_s = prior.window(qhi, t)[1]//pmin
    sieve = prior.prime_list(max_s)
    ps = sieve[bisect_left(sieve, pmin):bisect_right(sieve, pmax)]
    assert all(t**3 < p**10 and p*p <= t for p in ps)
    rows = []
    for q in range(qlo, qhi+1):
        factors = prior.factor(q)
        if factors is not None:
            assert (2*q)**5 > t**3 >= q**5
            row = one_q(t, q, factors, ps, sieve, s_floor, ell)
            rows.append(row)
            emit(dict(kind='q', T=t, **row))
    selected = {'all': rows, 'odd': [r for r in rows if r['q'] % 2 == 1],
                'even': [r for r in rows if r['q'] % 2 == 0]}
    groups = {g: {key: aggregate(rs, key, norm) for key in NAMES} for g, rs in selected.items()}
    counts = {g: {k: sum(row['counts'][k] for row in rs) for k in COUNT_NAMES}
              for g, rs in selected.items()}
    assert groups['all']['full']['signed'] == groups['odd']['full']['signed']
    assert groups['all']['full']['control_rms'] == groups['odd']['full']['control_rms']
    for g, parts in groups.items():
        assert abs(parts['full']['signed']-math.fsum(parts[k]['signed'] for k in NAMES[1:])) <= (
            2e-12*(1+sum(parts[k]['abs_pair'] for k in NAMES)))
        for part in parts.values():
            assert sum(part[k] for k in ('positive_pair', 'negative_pair', 'zero_pair')) == counts[g]['eligible']
    return dict(T=t, L=ell, TL3=norm, q_lo=qlo, q_hi=qhi, p_lo=pmin, p_hi=pmax,
                p_values=ps, s_cut_floor=s_floor, sieve_limit=max_s, counts=counts, groups=groups,
                max_pair_kernel_error=max((r['max_pair_kernel_error'] for r in rows), default=0.0),
                max_unit_kernel_error=max((r['kernel_error'] for r in rows), default=0.0),
                max_divisor_mean_error=max((r['divisor_mean_error'] for r in rows), default=0.0)), rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('T', type=int)
    t = parser.parse_args().T
    start = time.monotonic()
    prior.emit(dict(kind='start', T=t, python=sys.version.split()[0], numpy=np.__version__,
                    affinity=sorted(os.sched_getaffinity(0)),
                    address_space=resource.getrlimit(resource.RLIMIT_AS), sign_tolerance=SIGN_TOL))
    summary, _ = compute(t, prior.emit)
    prior.emit(dict(kind='summary', **summary))
    prior.emit(dict(kind='end', T=t, elapsed_seconds=time.monotonic()-start,
                    peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))


if __name__ == '__main__':
    main()
