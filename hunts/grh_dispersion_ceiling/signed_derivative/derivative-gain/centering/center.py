"""Center the frozen top and proper divisor pieces; price the Omega(m)=2 sub-sum."""
import argparse
import json
import math
from pathlib import Path
import resource
import sys
import time

import numpy as np

HERE = Path(__file__).resolve().parent
FINITE = HERE.parent / 'finite'
sys.path.insert(0, str(FINITE))
import diagnostic as d

ORIGINAL = (128, 256, 512, 1024, 2048, 4096)
HEIGHTS = (*ORIGINAL[:-1], 3072, ORIGINAL[-1])
ATOL, RTOL = 1e-10, 1e-12


def require(a, b, label):
    assert math.isclose(a, b, abs_tol=ATOL, rel_tol=RTOL), (label, a, b)


def emit(rec):
    print(json.dumps(rec, sort_keys=True, allow_nan=False, separators=(',', ':')))


def read_saved(t):
    path = FINITE / f't{t}.stdout'
    data = [json.loads(line) for line in path.read_text().splitlines()]
    start, *rows, summary, end = data
    assert [r['kind'] for r in data] == ['start']+['q']*len(rows)+['summary','end']
    assert all(r['T'] == t for r in data)
    return summary, rows


def big_omega(n):
    result = np.zeros(n+1, dtype=np.uint8)
    for p in d.prime_list(n):
        pp = p
        while pp <= n:
            result[pp::pp] += 1
            pp *= p
    return result


def check_small_omega(omega):
    for n in range(1, min(len(omega), 501)):
        left, count = n, 0
        for k in range(2, n+1):
            while left % k == 0:
                count += 1
                left //= k
            if left == 1:
                break
        assert int(omega[n]) == count, (n, int(omega[n]), count)


def residue_means(q):
    units = [m for m in range(1, q) if math.gcd(m, q) == 1]
    unit_residues = np.array(units)
    full, top, proper, _, _ = d.kernel_tables(q)
    errors = []
    counts = 0
    for div in range(1, q+1):
        if q % div:
            continue
        phi = sum(math.gcd(a, div) == 1 for a in range(div))
        mu = (-1)**len(d.factor(div))
        inv = pow(q//div, -1, div) if div > 1 else 0
        phases = [((m*inv) % div) for m in units]
        mean = phi*math.fsum(math.cos(math.tau*a/div) for a in phases)/len(units)
        require(mean, mu, (q, div, 'divisor mean'))
        errors.append(abs(mean-mu))
        counts += 1
    mu_q = (-1)**len(d.factor(q))
    for tbl, expected in ((top, mu_q), (proper, -mu_q), (full, 0)):
        observed = math.fsum(map(float, tbl[unit_residues]))/len(units)
        require(observed, expected, (q, 'table mean'))
        errors.append(abs(observed-expected))
    if q % 2 == 0:
        assert np.all(full == 0) and np.all(proper == -top)
    return full, len(units), counts, max(errors)


KEYS = ('raw_top', 'raw_proper', 'offset', 'centered_top', 'centered_proper',
        'S', 'omega2_S', 'rest_S', 'omega2_abs_m', 'oppose_abs_scaled')
COUNTS = ('pairs', 'unit_pairs', 'active_pairs', 'omega2_unit_pairs', 'omega2_active_pairs',
          'oppose_pairs', 'oppose_unit_pairs', 'oppose_active_pairs')


def aggregate(rows, scale):
    sums = {k: math.fsum(r[k] for r in rows) for k in KEYS}
    sums.update({k: sum(r[k] for r in rows) for k in COUNTS})
    require(sums['raw_top']-sums['offset'], sums['centered_top'], 'top')
    require(sums['raw_proper']+sums['offset'], sums['centered_proper'], 'proper')
    require(sums['centered_top']+sums['centered_proper'], sums['S'], 'centered total')
    require(sums['omega2_S']+sums['rest_S'], sums['S'], 'omega2 total')
    sums.update(normalized=sums['S']/scale, omega2_normalized=sums['omega2_S']/scale,
                rest_normalized=sums['rest_S']/scale, q_count=len(rows))
    return sums


def run(t):
    start = time.monotonic()
    if t in ORIGINAL:
        baseline, source = read_saved(t)
        provenance = f'../finite/t{t}.stdout'
    else:
        assert t == 3072
        baseline, source = d.compute(t)
        provenance = 'off-grid finite.compute(3072)'
    n, ell, scale = (baseline[k] for k in ('max_m', 'L', 'TL3'))
    a1, a2 = d.coefficients(t, n)
    omega = big_omega(n)
    check_small_omega(omega)
    assert np.all(a2[omega == 2] == 0), 'Omega=2 must have zero a2'
    x, y = d.C*a2, -ell*a1
    oppose = ((x > 0) & (y < 0)) | ((y > 0) & (x < 0))
    oppose &= np.minimum(np.abs(x), np.abs(y)) > ATOL + RTOL*np.maximum(np.abs(x), np.abs(y))
    opp_any = np.zeros(n+1, dtype=bool)
    opp_unit = np.zeros(n+1, dtype=bool)
    opp_active = np.zeros(n+1, dtype=bool)
    unit_classes = 0
    divisor_means = 0
    max_error = 0.0
    rows = []
    for r in source:
        q, lo, hi, w = (r[k] for k in ('q','m_lo','m_hi','weight'))
        assert d.window(q, t) == (lo, hi)
        mu_q = (-1)**len(r['primes'])
        kernel, phi, count, err = residue_means(q)
        unit_classes += phi
        divisor_means += count
        max_error = max(max_error, err)
        sl = slice(lo, hi+1)
        m = np.arange(lo, hi+1, dtype=np.int64)
        units = np.gcd(q, m) == 1
        k = kernel[m % q]
        active = units & (k != 0) & (w != 0)
        z = x[sl] + y[sl]
        offset = mu_q*w*float(np.sum(z[units]))
        mask2 = omega[sl] == 2
        vals2 = w*k[mask2]*z[mask2]
        omega2_s = float(np.sum(vals2))
        op = oppose[sl]
        opp_any[sl] |= op
        opp_unit[sl] |= op & units
        opp_active[sl] |= op & active
        # Reuse the saved projection totals, rather than recalculate the historical full sum.
        full, top, proper = (r['parts'][part]['signed'] for part in ('full','top','proper'))
        centered_top, centered_proper = top-offset, proper+offset
        require(centered_top+centered_proper, full, (t, q, 'centered sum'))
        if q % 2 == 0:
            assert full == omega2_s == 0 and centered_top == -centered_proper
        row = dict(kind='q', T=t, q=q, m_lo=lo, m_hi=hi, mu_q=mu_q, weight=w, raw_top=top,
                   raw_proper=proper, offset=offset, centered_top=centered_top, centered_proper=centered_proper,
                   S=full, omega2_S=omega2_s, rest_S=full-omega2_s, omega2_abs_m=float(np.sum(np.abs(vals2))),
                   pairs=len(m), unit_pairs=int(units.sum()), active_pairs=int(active.sum()),
                   omega2_unit_pairs=int((mask2 & units).sum()), omega2_active_pairs=int((mask2 & active).sum()),
                   oppose_pairs=int(op.sum()), oppose_unit_pairs=int((op & units).sum()),
                   oppose_active_pairs=int((op & active).sum()),
                   oppose_abs_scaled=float(np.sum(np.abs(w*k[op])*np.minimum(np.abs(x[sl][op]), np.abs(y[sl][op])))))
        rows.append(row)
        emit(row)
    groups = {key: aggregate(sub, scale) for key, sub in (
        ('all', rows), ('odd', [r for r in rows if r['q']%2]), ('even', [r for r in rows if not r['q']%2]))}
    require(groups['all']['S'], baseline['groups']['all']['full']['signed'], (t, 'saved aggregate'))
    for key in KEYS:
        require(groups['odd'][key]+groups['even'][key], groups['all'][key], (t, key))
    emit(dict(kind='summary', T=t, provenance=provenance, TL3=scale, groups=groups,
              max_residue_mean_error=max_error, modulus_unit_classes_checked=unit_classes,
              divisor_means_checked=divisor_means, omega2_exact_zero_table_entries=int((omega==2).sum()),
              meaningful_atol=ATOL, meaningful_rtol=RTOL,
              distinct_oppose_all=int(opp_any.sum()), distinct_oppose_units=int(opp_unit.sum()),
              distinct_oppose_active=int(opp_active.sum()), affinity=sorted(__import__('os').sched_getaffinity(0)),
              address_space=resource.getrlimit(resource.RLIMIT_AS), seconds=time.monotonic()-start,
              peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))


def table():
    print('T group q top proper offset top_centered proper_centered S S/TL3 Omega2 rest meaningful_pairs distinct_meaningful_m')
    summaries = {}
    for t in HEIGHTS:
        recs = [json.loads(line) for line in (HERE/f't{t}.stdout').read_text().splitlines()]
        *rows, s = recs
        assert s['kind'] == 'summary' and s['T'] == t and all(r['kind']=='q' and r['T']==t for r in rows)
        assert len(s['affinity']) == 1 and s['address_space'] == [891289600]*2
        assert s['seconds'] < 100 and s['peak_rss_kib'] <= 850*1024
        summaries[t] = s
        for group, a in s['groups'].items():
            vals = ('raw_top','raw_proper','offset','centered_top','centered_proper','S','normalized',
                    'omega2_S','rest_S','oppose_active_pairs')
            print(t, group, a['q_count'], *(f'{a[k]:.10g}' for k in vals),
                  s['distinct_oppose_active'] if group=='all' else '-')
    print('T pairs unit_pairs active_pairs omega2_unit_pairs omega2_active_pairs oppose_pairs oppose_unit_pairs distinct_oppose_all distinct_oppose_units mean_maxerr seconds peak_kib')
    for t, s in summaries.items():
        a = s['groups']['all']
        print(t, *(a[k] for k in COUNTS if k!='oppose_active_pairs'), s['distinct_oppose_all'],
              s['distinct_oppose_units'], f"{s['max_residue_mean_error']:.3g}",
              f"{s['seconds']:.3f}", s['peak_rss_kib'])
    print('PASS', len(summaries), 'heights;', sum(s['divisor_means_checked'] for s in summaries.values()),
          'divisor means;', sum(s['modulus_unit_classes_checked'] for s in summaries.values()),
          'conductors times unit residue classes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('T', type=int, nargs='?', choices=HEIGHTS)
    parser.add_argument('--table', action='store_true')
    args = parser.parse_args()
    if args.table and args.T is None:
        table()
    elif args.T is not None and not args.table:
        run(args.T)
    else:
        parser.error('specify either a height or --table')
