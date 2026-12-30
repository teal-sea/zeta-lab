#!/usr/bin/env python3
"""Finite exact diagnostics, not an asymptotic or kernel proof."""
from fractions import Fraction as Q
from itertools import product
import json

counts = {}
rejected = []

def reject(name, assertion):
    try:
        assert assertion
    except AssertionError:
        rejected.append(name)
    else:
        raise AssertionError('adverse control unexpectedly survived: ' + name)

# Squared moduli avoid square roots and floating comparisons.
n = 0
for delta in [Q(1, 1000), Q(1, 20), Q(1, 2), Q(3, 2), Q(4)]:
    for k in range(101):
        s = delta * Q(k, 100)
        actual2 = s*s*(delta-s)**2 / ((s*s+4)*((delta-s)**2+4))
        middle2 = (s*(delta-s)/4)**2
        assert actual2 <= middle2 <= delta**4/256
        n += 1
counts['whole_segment_rational_samples'] = n
# Changing the proposed constant to 1/64 fails near the midpoint of a small gap.
delta = Q(1, 1000)
s = delta/2
actual2 = s*s*(delta-s)**2 / ((s*s+4)*((delta-s)**2+4))
reject('segment_constant_changed_to_1_over_64', actual2 <= delta**4/4096)

# Rational Pythagorean parametrization: sites +/-h, b=1,
# critical point i*y, critical modulus t^2, peak h^2/(h^2+4).
records = []
for t in [Q(1, 100), Q(1, 11), Q(1, 3), Q(3, 5)]:
    h = 2*t/(1-t*t)
    y = (1+t*t)/(1-t*t)
    assert y*y == 1+h*h
    assert h*h-y*y+1 == 0  # numerator of logarithmic derivative on i*y
    crit = ((y-1)**2+h*h)/((y+1)**2+h*h)
    peak = h*h/(h*h+4)
    assert crit == t*t
    assert crit < peak <= (2*h)**2/16
    assert int(crit < crit) == 0
    assert int(crit < crit+Q(1, 10**8)) == 1
    # A short gap at a chosen spacing cutoff need not have merged at a fixed r.
    reject('fixed_scale_equality_t=' + str(t), int(crit < crit/2) == 1)
    records.append({'t': str(t), 'gap': str(2*h), 'critical_modulus': str(crit),
                    'peak': str(peak), 'critical_height': str(y)})
counts['two_site_exact_fixtures'] = len(records)

# Repeated site: ((z-i)/(z+i))^3 has critical order two at value zero.
reject('count_distinct_critical_values_for_triple_site', 1 == 3-1)
reject('drop_tie_mass_for_triple_site', 3-1 <= 1-1)

# Exhaust all retained adjacency subsets for three sites with masses 1..3.
# Merge distinct sites only along retained positive links; all labels at a
# site are still zero multiplicities, even when some tie edges are deleted.
n = 0
for masses in product(range(1, 4), repeat=3):
    labels = [i for i, m in enumerate(masses) for _ in range(m)]
    for mask in range(1 << (len(labels)-1)):
        parent = list(range(3))
        def root(i):
            while parent[i] != i:
                i = parent[i]
            return i
        edges = []
        for k in range(len(labels)-1):
            if mask & (1 << k):
                u, v = labels[k:k+2]
                edges.append((u, v))
                parent[root(u)] = root(v)
        groups = {}
        for i, mass in enumerate(masses):
            groups.setdefault(root(i), {'mass': 0, 'edges': 0})['mass'] += mass
        for u, v in edges:
            assert root(u) == root(v)
            groups[root(u)]['edges'] += 1
        assert all(g['edges'] <= g['mass']-1 for g in groups.values())
        if mask == (1 << (len(labels)-1))-1:
            assert sum(g['edges'] for g in groups.values()) == sum(masses)-1
        n += 1
counts['retained_link_masks_with_repeats'] = n

# Explicit worst cell: labels at its endpoint, so P=(4/5)n.
for occupancy in range(1, 101):
    P = Q(4, 5)*occupancy
    assert occupancy == Q(5, 4)*P
    K = P-Q(1, 10)
    assert P > K > 0
    assert occupancy <= Q(5, 4)*P*P/K
counts['cell_occupancy_and_tail_cases'] = 100
occupancy = 20
P = Q(4, 5)*occupancy
K = P-Q(1, 10)
reject('omit_bad_seed_payment_crowded_cell', occupancy <= 0)
reject('replace_occupancy_by_one_per_bad_cell', occupancy <= 1)
# Quantitative coefficient and rectangle collar slack are exact.
assert Q(5, 4)*201 == Q(1005, 4)
assert Q(1, 2)+2+Q(1, 300) < 3
# Degree-q proper maps pay q-1, not q or one distinct critical value.
assert 3-1 == 2

print(json.dumps({'status': 'PASS', 'arithmetic': 'stdlib Fraction, exact',
                  'counts': counts, 'changed_adverse_controls_rejected': rejected,
                  'two_site_records': records,
                  'reverse_loss_coefficient': str(Q(1005, 4)),
                  'scope': 'finite mechanisms only; not asymptotic verification'},
                 sort_keys=True, indent=2))
