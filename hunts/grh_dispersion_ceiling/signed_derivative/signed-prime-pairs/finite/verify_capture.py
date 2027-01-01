"""Recalculate totals and rotation RMS from the saved conductor rows, without NumPy."""
import argparse
import json
from math import fsum, gcd, isclose, isfinite, pi, prod, sqrt
from pathlib import Path
import statistics

HEIGHTS = (512, 1024, 2048, 3072, 4096, 8192, 12288, 16384)
PARTS = ('full', 'small', 'transition', 'large')


def close(a, b):
    assert isclose(a, b, rel_tol=2e-12, abs_tol=2e-10), (a, b)


def verify(root, t):
    base = root / f't{t}'
    assert not base.with_suffix('.stderr').read_bytes()
    assert 'exit_status=0' in base.with_suffix('.receipt').read_text().splitlines()
    rec = [json.loads(line) for line in base.with_suffix('.stdout').read_text().splitlines()]
    assert all(r['T'] == t for r in rec)
    start, *rows, summary, end = rec
    assert [r['kind'] for r in rec] == ['start'] + ['q']*len(rows) + ['summary', 'end']
    assert start['address_space'] == [891289600]*2 and len(start['affinity']) == 1
    assert end['elapsed_seconds'] < 100 and end['peak_rss_kib'] < 850*1024
    qlo, qhi = summary['q_lo'], summary['q_hi']
    assert (2*qlo)**5 > t**3 >= (2*(qlo-1))**5 and qhi**5 <= t**3 < (qhi+1)**5
    assert summary['sieve_limit'] == int(qhi*t/pi)//summary['p_lo']
    cut = summary['s_cut_floor']
    assert cut**20 <= t**13 < (cut+1)**20
    assert [r['q'] for r in rows] == [q for q in range(qlo, qhi+1)
                                    if not any(q%(p*p) == 0 for p in range(2, int(sqrt(q))+1))]
    for r in rows:
        q = r['q']
        n = r['phi_q']
        units = [u for u in range(q) if gcd(u,q) == 1]
        assert n == len(units) == len(r['unit_hist']) and q == prod(r['factors'])
        assert len(r['eligible_pairs_sha256']) == 64
        assert sum(r['unit_hist']) == r['counts']['eligible']
        assert r['counts']['prime_in_window'] == sum(v for k,v in r['counts'].items() if k != 'prime_in_window')
        if r['b']:
            assert (r['b'] > 0) == (len(r['factors'])%2 == 0)
        for k in PARTS:
            v = r['parts'][k]
            a = v['rotations']
            assert len(a) == n and all(isfinite(x) for x in a)
            assert v['positive_pair'] + v['negative_pair'] + v['zero_pair'] == r['counts']['eligible']
            close(v['signed'], a[0])
            close(v['control_mean'], fsum(a)/n)
            close(0.0, fsum(a)/n)
            close(v['control_variance'], statistics.pvariance(a))
        for i in range(n):
            close(r['parts']['full']['rotations'][i], fsum(r['parts'][k]['rotations'][i] for k in PARTS[1:]))
        if q%2 == 0:
            assert not any(r['parts']['full']['rotations'])
            assert r['parts']['full']['signed'] == r['parts']['full']['abs_pair'] == 0
    for g, group in summary['groups'].items():
        selected = rows if g == 'all' else [r for r in rows if r['q']%2 == (g == 'odd')]
        assert all(v == sum(r['counts'][k] for r in selected) for k,v in summary['counts'][g].items())
        for key, v in group.items():
            sub = [r['parts'][key] for r in selected]
            close(v['signed'], fsum(a['signed'] for a in sub))
            close(v['abs_q'], fsum(abs(a['signed']) for a in sub))
            close(v['abs_pair'], fsum(a['abs_pair'] for a in sub))
            close(v['control_rms'], sqrt(fsum(statistics.pvariance(a['rotations']) for a in sub)))
            close(v['normalized'], v['signed']/summary['TL3'])
            close(v['control_rms_normalized'], v['control_rms']/summary['TL3'])
    return summary, end


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('capture_dir', nargs='?', default='.')
    args = parser.parse_args()
    results = [verify(Path(args.capture_dir), t) for t in HEIGHTS]
    print('| T | Eligible | Odd eligible | S | S/(T L³) | Abs q | Abs (q,m) | Rotation RMS | S/RMS | +q/-q/0q |')
    print('|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for s, _ in results:
        a, counts = s['groups']['all']['full'], s['counts']
        print(f"| {s['T']} | {counts['all']['eligible']} | {counts['odd']['eligible']} | {a['signed']:.9g} | "
              f"{a['normalized']:.9g} | {a['abs_q']:.9g} | {a['abs_pair']:.9g} | {a['control_rms']:.9g} | "
              f"{a['centered_observed_over_rms']:.7g} | {a['positive_q']}/{a['negative_q']}/{a['zero_q']} |")
    print('\n| T | Parity | Small | Transition | Large | Full | Control RMS small / transition / large |')
    print('|---:|:---|---:|---:|---:|---:|---:|')
    for s, _ in results:
        for g in ('odd', 'even', 'all'):
            a = s['groups'][g]
            vals = ' | '.join(f"{a[k]['signed']:.9g}" for k in PARTS[1:] + PARTS[:1])
            rmss = ' / '.join(f"{a[k]['control_rms']:.7g}" for k in PARTS[1:])
            print(f"| {s['T']} | {g} | {vals} | {rmss} |")
    print('\n| T | Candidate pairs | s-cut rejected | Order rejected after cut | Nonunits rejected after cuts | Sieve max | Seconds | RSS KiB |')
    print('|---:|---:|---:|---:|---:|---:|---:|---:|')
    for s, end in results:
        counts = s['counts']['all']
        print(f"| {s['T']} | {counts['prime_in_window']} | {counts['rejected_s_cut']} | "
              f"{counts['rejected_order_after_cut']} | {counts['rejected_nonunit_after_cuts']} | "
              f"{s['sieve_limit']} | {end['elapsed_seconds']:.4f} | {end['peak_rss_kib']} |")
    signs = [s['groups']['all']['full']['sign'] for s,_ in results]
    print('\nFull sign changes at heights:', [b for a,b,i,j in zip(HEIGHTS, HEIGHTS[1:], signs, signs[1:]) if i*j < 0])
    print('Maximum unit kernel, pair kernel and divisor mean errors:',
          *(max(s[key] for s,_ in results) for key in ('max_unit_kernel_error', 'max_pair_kernel_error',
                                                      'max_divisor_mean_error')))
    print('PASS: capture shape, bounds, support summaries, arm alignment, signed/absolute totals and RMS.')


if __name__ == '__main__':
    main()
