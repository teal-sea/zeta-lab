#!/usr/bin/env python3
"""Exact every-real-refit separation for the fixed scalar information class."""
from fractions import Fraction as Q
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]

def main():
    fixture = json.loads((ROOT / 'contact-scalar-comparison.json').read_text())
    f = {k: Q(v['exact']) for k, v in fixture.items()}
    anchors = json.JSONDecoder().raw_decode((ROOT/'ordered_contacts/stdout.txt').read_text())[0]
    assert f['delta'] == Q(anchors['refit_delta'])
    assert f['t0'] == Q(anchors['t0_anchor'])
    assert f['lambda'] == Q(88394823289,50000000000)
    x1, x2 = f['x1'], f['x2']
    assert f['x0'] + x1 + x2 == 1 and min(f['x0'], x1, x2) >= 0
    assert x1 == Q('0.27314722') and x2 == Q('0.00749071')
    linear = x1 + (1 + f['lambda']/2)*x2
    A = f['delta'] - x2/4
    B = -2*f['delta']*f['t0'] - x2
    C = Q(8,27) - x1 - x2
    discriminant_gap = 4*A*C - B*B
    minimum = C - B*B/(4*A)
    assert A > Q('0.0048') and minimum > Q('0.0000000029')
    assert linear < f['unrounded_lower_allowance']
    # V(t) - cost(t) = A*(t+B/(2*A))**2 + minimum for all real t.
    assert discriminant_gap > 0
    assert A*(B/(2*A))**2 + minimum == C
    J = x1 + 2*x2
    primary = json.loads((ROOT/'contact_price/stdout.json').read_text())
    new = Q(primary['improved'])
    assert new == f['R_new'] and J > new
    # The new joint inequality fails even without the k>=3 tail.
    m = Q(3,10**6)
    d = Q(primary['center_density_threshold'])
    center_charge = m*max(0,x1-d)
    failure = J + center_charge - Q(primary['R'])
    assert failure > 0
    computed = {'linear_cost': linear, 'A': A, 'B': B, 'C': C,
                '4AC_minus_B2': discriminant_gap, 'polynomial_minimum': minimum,
                'J': J, 'gap_over_new': J-new, 'additive_center_charge': center_charge,
                'failure_of_new_joint_constraint': failure}
    assert all(value == f[key] for key, value in computed.items())
    # Changed population: increasing x1 must be caught, not accepted as a separator.
    bad_x1 = x1 + Q(1,10**6)
    rejected = 0
    for condition in (bad_x1+(1+f['lambda']/2)*x2 < f['unrounded_lower_allowance'],
                      Q(8,27)-bad_x1-x2-B*B/(4*A) > 0):
        try:
            assert condition
        except AssertionError:
            rejected += 1
    assert rejected == 2
    print(json.dumps({'status':'PASS', 'scope':'fixed profiles, old scalar linear budget and every real refit t; not a zeta population',
                      'all_real_t_by_completed_square':True,
                      'old_linear_pass':True, 'new_bound_fail':True,
                      'changed_control_rejections':rejected,
                      'exact':{k:str(v) for k,v in computed.items()}},indent=2,sort_keys=True))

if __name__ == '__main__':
    main()
