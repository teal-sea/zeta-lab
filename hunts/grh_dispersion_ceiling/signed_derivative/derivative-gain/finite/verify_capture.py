"""Verify saved captures and render tables from their unrounded numbers."""
import json
from math import fsum, gcd, isclose, isfinite, isqrt, log, pi
from pathlib import Path

HEIGHTS = (128, 256, 512, 1024, 2048, 4096)
PARTS = ('full', 'top', 'proper')
FIELDS = ('cM2', 'LM1', 'signed', 'abs_m', 'abs_cM2_m', 'abs_LM1_m',
          'square_cM2', 'square_LM1', 'cross', 'square_signed')
CONTROLS = ('changed_sign', 'no_proper', 'no_unit_indicator', 'wrong_gauss')


def close(a, b):
    assert isfinite(a) and isfinite(b) and isclose(a, b, abs_tol=2e-10, rel_tol=2e-12), (a, b)


def receipt(label):
    assert 'exit_status=0\n' in Path(label+'.receipt').read_text()
    assert not Path(label+'.stderr').read_bytes()


def read_height(t):
    label = f't{t}'
    receipt(label)
    data = [json.loads(line) for line in Path(label+'.stdout').read_text().splitlines()]
    start, *rows, summary, end = data
    assert [r['kind'] for r in data] == ['start']+['q']*len(rows)+['summary','end']
    assert all(r['T'] == t for r in data)
    assert len(start['affinity']) == 1 and start['address_space'] == [891289600]*2
    assert 0 < end['peak_rss_kib'] <= 850*1024 and 0 <= end['elapsed_seconds'] < 100
    cube = t**3
    qs = [q for q in range(1, t) if q**5 <= cube < (2*q)**5 and
          all(q % (d*d) for d in range(2, isqrt(q)+1))]
    assert [r['q'] for r in rows] == qs
    assert sum(r['m_hi']-r['m_lo']+1 for r in rows) == summary['m_pairs']
    semiprimes = [q for q in qs if any(q % p == 0 for p in range(2, isqrt(q)+1)) and
                  sum(q % d == 0 for d in range(1, q+1)) == 4]
    for r in rows:
        q = r['q']
        assert r['phi'] == sum(gcd(q, n) == 1 for n in range(q))
        assert r['semiprime'] == (q in semiprimes)
        lower, upper = q*t/(2*pi), q*t/pi
        assert r['m_lo']-1 <= lower < r['m_lo'] <= r['m_hi'] <= upper < r['m_hi']+1
        if q % 2 == 0:
            assert all(r['parts']['full'][k] == 0 for k in FIELDS)
            assert r['parts']['top']['signed'] == -r['parts']['proper']['signed']
            assert r['controls']['wrong_gauss'] == 0
        for k in ('cM2','LM1','signed'):
            close(r['parts']['full'][k], sum(r['parts'][part][k] for part in ('top','proper')))
    norm = t*log(t/(2*pi))**3
    close(summary['TL3'], norm)
    for name in ('all','semiprime','rest'):
        subset = [r for r in rows if name == 'all' or r['semiprime'] == (name == 'semiprime')]
        for part in PARTS:
            reported = summary['groups'][name][part]
            cells = [r['parts'][part] for r in subset]
            for k in FIELDS:
                close(reported[k], fsum(cell[k] for cell in cells))
            x, y, s = (reported[k] for k in ('cM2','LM1','signed'))
            close(s, x-y)
            close(reported['normalized'], s/norm)
            close(reported['price'], 4*pi*(225/256)*s/norm)
            close(reported['negative_part_normalized'], max(0, -s)/norm)
            qabs = fsum(abs(cell['signed']) for cell in cells)
            close(reported['abs_q'], qabs)
            close(reported['triangle_q'], fsum(abs(cell['cM2'])+abs(cell['LM1']) for cell in cells))
            close(reported['triangle_m'], reported['abs_cM2_m']+reported['abs_LM1_m'])
            for tag, denom in [('q', qabs), ('m', reported['abs_m'])]:
                value = reported['abs_signed_over_abs_'+tag]
                if denom:
                    close(value, abs(s)/denom)
                else:
                    assert value is None and s == 0
            assert reported['q_count'] == len(cells)
            assert reported['zero_q'] == sum(cell['signed'] == 0 for cell in cells)
            assert reported['positive_q'] == sum(cell['signed'] > 0 for cell in cells)
            assert reported['negative_q'] == sum(cell['signed'] < 0 for cell in cells)
    for k in CONTROLS:
        close(summary['controls'][k], fsum(r['controls'][k] for r in rows))
    even_rows = [r for r in rows if r['q'] % 2 == 0]
    even_top = fsum(r['parts']['top']['signed'] for r in even_rows)
    return (summary, len(even_rows), even_top, start, end)


def table(headers, rows):
    print('| ' + ' | '.join(headers) + ' |')
    print('|'+'---|'*len(headers))
    for row in rows:
        print('| ' + ' | '.join(f'{v:.9g}' if isinstance(v, float) else str(v) for v in row) + ' |')
    print()


def main():
    receipt('check')
    assert Path('check.stdout').read_text().splitlines()[-1].startswith('PASS ')
    data = [read_height(t) for t in HEIGHTS]
    main_metrics, abs_metrics, splits, mutations, resources = [], [], [], [], []
    for summary, evens, even_top, start, end in data:
        t = summary['T']
        g = summary['groups']
        a = g['all']['full']
        main_metrics.append((t, a['q_count'], a['cM2'], a['LM1'], a['signed'], a['normalized'],
                             a['price'], a['negative_part_normalized']))
        abs_metrics.append((t, a['abs_q'], a['abs_m'], a['triangle_q'], a['triangle_m'],
                            a['abs_signed_over_abs_q'], a['abs_signed_over_abs_m'],
                            a['abs_signed_over_moment_totals']))
        splits.append((t, evens, '+{positive_q}/-{negative_q}/0:{zero_q}'.format(**a),
                       g['all']['top']['signed'], g['all']['proper']['signed'], even_top,
                       g['semiprime']['full']['q_count'], g['semiprime']['full']['signed'], g['rest']['full']['signed']))
        mutations.append((t, *(summary['controls'][k] for k in CONTROLS)))
        resources.append((t, start['python'], start['numpy'], summary['m_pairs'], summary['max_m'],
                          end['elapsed_seconds'], end['peak_rss_kib']))
    for k in CONTROLS:
        assert all(not isclose(summary['controls'][k], summary['groups']['all']['full']['signed'],
                               abs_tol=2e-10, rel_tol=2e-12) for summary, *_ in data)
    print('PASS: all six saved height captures, conductor sets and window endpoints, sums, partitions, controls and resource records.\n')
    table(('T','q count','cM2','LM1','S','S / (T L^3)','Score price','Negative part / (T L^3)'), main_metrics)
    table(('T','Abs q','Abs (q,m)','Triangle q','Triangle (q,m)','abs(S) / Abs q','abs(S) / Abs (q,m)',
           'abs(S) / (abs(cM2) + abs(LM1))'), abs_metrics)
    table(('T','Even q','Conductor signs','Top d=q','Proper d<q','Even top d=q','Semiprime q count',
           'Semiprime S','Rest S'), splits)
    table(('T','Changed sign','No proper divisors','No unit indicator','Wrong Gauss convention'), mutations)
    table(('T','Python','NumPy','Pairs (q,m)','Max m stored','Internal elapsed s','Peak RSS KiB'), resources)


if __name__ == '__main__':
    main()
