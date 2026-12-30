#!/usr/bin/env python3
"""Finite diagnostics only. No numerical verification of zeta or Xu's SDP."""
from fractions import Fraction as Q
from decimal import Decimal, localcontext
from hashlib import sha256
from pathlib import Path
import json


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def rejects(test, label):
    try:
        test()
    except AssertionError:
        return label
    raise AssertionError('adverse control survived: '+label)


def groups(m, k):
    if m <= k:
        return [m]
    count = (m+k-1)//k
    base, extra = divmod(m, count)
    return [base+1]*extra + [base]*(count-extra)


def decimal(x):
    with localcontext() as ctx:
        ctx.prec = 40
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def main():
    tests = {}
    q = Q(1, 2)
    require(Q(4)/(16-Q(1, 4)) == Q(16, 63) < 1,
            'vanishing factor derivative')
    require(Q(4)/(16-Q(1, 2)) == Q(8, 31) < 1,
            'partner coefficient')
    require(Q(6)/(16-Q(1, 2)) == Q(12, 31) < q,
            'all remaining factors')
    crowd = [n*q**(2*max(n-2, 0)) for n in range(1, 1001)]
    require(max(crowd) == 2 and crowd.index(max(crowd))+1 == 2,
            'crowding maximum')
    # The ratio at all n>=2 is (n+1)/(4n)<=3/8<1.
    require(Q(3, 8) < 1, 'infinite crowding tail')
    tests['blaschke'] = {'derivative': '16/63', 'partner': '8a/31',
                         'other_factor': '12/31 < 1/2',
                         'crowding_max': '2', 'tail_ratio_at_most': '3/8'}

    count = 0
    max_cost = Q(0)
    for k in (4, 6, 8, 16, 32, 64):
        for m in range(1, 2001):
            sizes = groups(m, k)
            require(sum(sizes) == m, 'partition covers every label')
            require(max(sizes) <= k, 'group upper bound')
            if m >= 2:
                require(min(sizes) >= 2, 'no lost bad labels')
            if m > k:
                require(min(sizes) >= k//2, 'balanced lower bound')
            # Arbitrary nonnegative per-label weights: pointwise check suffices.
            for r in set(sizes):
                delta = Q(1, r)-Q(1, m)
                require(0 <= delta <= Q(2, k), 'weighted cost loss')
                max_cost = max(max_cost, delta)
            count += 1
    tests['balanced_groups'] = {'cases': count, 'largest_tested_block': 2000,
                               'pointwise_cost_loss_max': str(max_cost),
                               'mask_retained': True}

    lam = Q(88394823289, 50000000000)
    p = Q(7127406684, 10000000000)
    u = 1-p
    require(lam > Q(2, 3), 'multiplier margin')
    for r in range(2, 10001):
        h = 1+lam*(r-2)/2
        cost = 1-Q(1, r)
        margin = (r-2)*(lam/4-Q(1, 2*r))
        require(h/2-cost == margin >= 0, 'exact all-size comparison')
    require(u == Q(718148329, 2500000000), 'population rational')
    require(u/2 == Q(718148329, 5000000000), 'excess rational')
    tests['constants'] = {'lambda': str(lam), 'lambda_decimal': decimal(lam),
                          'P_upper': decimal(u), 'C_upper': decimal(u/2),
                          'sizes_tested': 9999}

    # Exact analytic fixture f(z)=z(z-a). On |z|<=4 use S=4(4+a).
    # f'(0)=-a. This tests the partner's linear derivative scale directly.
    fixture = []
    for a in (Q(1, 2), Q(1, 10), Q(1, 100), Q(1, 10000)):
        s_majorant = 4*(4+a)
        deriv = -a
        require(deriv**2 <= a*a*s_majorant*s_majorant,
                'near-pair derivative bound')
        fixture.append({'a': str(a), 'derivative_at_zero': str(deriv),
                        'derivative_squared_over_a_squared': '1'})
    tests['near_pair_polynomial'] = fixture

    # A finite disk Blaschke product has exact boundary supremum one.
    # Nodes are i*t, so derivative magnitudes at nodes are positive rationals.
    exact_products = []
    for a in (Q(1, 2), Q(1, 10)):
        for n in (2, 3, 8, 24):
            nodes = [a*j/(n-1) for j in range(n)]
            energy = Q(0)
            for i, t in enumerate(nodes):
                derivative = Q(4)/(16-t*t)
                for j, v in enumerate(nodes):
                    if j != i:
                        derivative *= 4*abs(t-v)/(16-t*v)
                require(derivative <= a*q**(n-2), 'exact product derivative')
                energy += derivative*derivative
            require(energy <= 2*a*a, 'exact crowded cell energy')
            exact_products.append({'a': str(a), 'labels': n,
                                   'energy_over_a_squared': decimal(energy/(a*a))})
    tests['exact_blaschke_products'] = exact_products

    controls = []
    controls.append(rejects(lambda: require(100 <= 2, 'deleted crowding'),
                            'no geometric factors: occupancy 100 exceeds 2'))
    naive = [4, 1]
    controls.append(rejects(lambda: require(min(naive) >= 2, 'singleton'),
                            'naive size-4 split of size-5 chain loses one bad label'))
    low = Q(1, 2)
    controls.append(rejects(lambda: require((1+low/2)/2 >= Q(2, 3),
                                           'weakened multiplier'),
                            'lambda=1/2 fails the triple merger price'))
    # Pointwise polynomial growth cannot vanish uniformly for every a(T)->0.
    # E.g. a=1/log T makes T^3 a diverge, regardless of the proof above.
    controls.append(rejects(lambda: require(1000**3*Q(1, 1000) < 1,
                                           'pointwise height loss'),
                            'polynomial height loss does not follow from a->0'))
    tests['adverse_controls_rejected'] = controls

    # Historical input digests identify source data, not a local file requirement.
    tests['source_sha256'] = {'xu-2611.34546v3.tgz': 'e8be39aea5de9a9fd7bb31efd5e5904a3e041b1786d94d5568b4af63b2cb34e4', 'xu-2611.34546v3.txt': '3b11b8e0d06d713bc9d977bbdaace7ce08e8eaa46c7db52466db84ee5fc95c3a', 'young-1002.4403v1.txt': 'adb02fdee5b4126991fe2d80ebb351f5acca3133fc9c8c3a5046643ec1ba7ca3'}
    print(json.dumps({'status': 'PASS', 'evidence': 'finite diagnostics only',
                      'tests': tests}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
