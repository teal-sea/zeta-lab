#!/usr/bin/env python3
"""Light stdlib controls. Floats are scouts, rational assertions are exact."""
import json
import math
from fractions import Fraction as Q

results = {}


def mul(p, q):
    out = [Q(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def derivative(p):
    return [i*p[i] for i in range(1, len(p))]


def require_failure(fn):
    try:
        fn()
    except AssertionError:
        return True
    raise AssertionError('adverse assertion unexpectedly survived')


def false_leq(a, b):
    assert a <= b


# Exact rational finite Blaschke examples B=(B_two_site)^m, b=1.
# For u rational, d=2u/(1-u^2), s=(1+u^2)/(1-u^2), rho=u^2.
# Critical sites +/-d+i have order m-1 and i*s has order one.
exact = []
for u in [Q(0), Q(1, 1000000), Q(1, 10), Q(1, 3)]:
    d = 2*u/(1-u*u)
    s = (1+u*u)/(1-u*u)
    assert s*s == 1+d*d
    assert (s-1)/(s+1) == u*u
    num, den = [1+d*d, Q(-2), Q(1)], [1+d*d, Q(2), Q(1)]
    nd, dn = mul(derivative(num), den), mul(num, derivative(den))
    assert [a-b for a, b in zip(nd, dn)] == [-4*(1+d*d), Q(0), Q(4), Q(0)]
    for m in [1, 2, 7]:
        if u == 0:
            # The two sites coincide, giving B=((z-i)/(z+i))^(2m).
            assert (2*m-1) == 2*(m-1)+1
            exact.append({'u': str(u), 'm': m, 'total_order': 2*m-1})
            continue
        assert s < 2
        for r in [Q(1, 10**12), Q(1, 10**5), Q(1, 10)]:
            R = 2*(m-1) + int((u*u)**m < r)
            assert R in [2*m-2, 2*m-1]
        exact.append({'u': str(u), 'm': m, 'critical_modulus': str((u*u)**m)})
results['exact_two_site_cases'] = len(exact)

# Adverse case with an inverse component leaving the source box through its top.
# u=1/3 => d=3/4, s=5/4, base rho=1/9. Set m=7, r=10^-5.
u, m, r = Q(1, 3), 7, Q(1, 10**5)
d, s = Q(3, 4), Q(5, 4)
critical_value = Q(1, 9)**m
top_value = Q(25, 153)**m
assert critical_value < r and top_value < r
# Along x=0, 5/4<=y<=2, the base value (y^2-2y+1+d^2)/(y^2+2y+1+d^2)
# increases from its minimum at y=s. Therefore this entire path is in U_r.
assert s*s == 1+d*d
P = 2*m/(1+d*d)
K = Q(8)
assert P > K
R, short_gap_budget = 2*m-1, 2*(m-1)
results['escape_case'] = {
    'critical_order_in_box': R,
    'gap_budget_cutoff_1_over_10': short_gap_budget,
    'P_cell_center_0': str(P),
    'critical_modulus_exact': str(critical_value),
    'top_modulus_exact': str(top_value),
    'r_exact': str(r),
    'path_to_top_in_sublevel': True,
    'dropping_bad_potential_term_rejected': require_failure(
        lambda: false_leq(R, short_gap_budget)),
}

# Discrete convolution control, including dense cells and remote cells.
occupancy = {-30: 9, -4: 2, -1: 1, 0: 40, 1: 3, 8: 7, 45: 11}
centers = list(range(-300, 301))
P2 = 0.0
for j in centers:
    p = sum(n/(1+(k-j)**2) for k, n in occupancy.items())
    P2 += p*p
n2 = sum(n*n for n in occupancy.values())
assert P2 <= 25*n2
for K in [1, 5, 20, 50]:
    ps = [sum(n/(1+(k-j)**2) for k, n in occupancy.items()) for j in centers]
    assert sum(p for p in ps if p > K) <= sum(p*p for p in ps)/K + 1e-10
results['finite_convolution'] = {'sum_P2': P2, '25_sum_n2': 25*n2, 'cells': len(centers)}

# Far tails are not zero, even when the local box has no labels.
remote_R, remote_m = Q(100), 10000
remote_P = 2*remote_m/(1+remote_R*remote_R)
assert remote_P > 1
results['dropping_far_tail_rejected'] = require_failure(lambda: false_leq(remote_P, 0))

# Check the analytic per-cell constants and the half-plane disk geometry.
reference_checks = 0
for k in range(901):
    d0 = -2.25 + 4.5*k/900
    re = (d0*d0+.75)/((d0*d0+.75)**2+d0*d0)
    assert 2*re > 1/64
    for y in [1.0, 1.25, 1.5, 1.75, 2.0]:
        for x in [-.5, 0, .5]:
            ratio = (x*x+(y-.5)**2)/(x*x+y*y)
            assert ratio <= 10/17+1e-15
    reference_checks += 1
assert (4+7*math.log(512))/math.log(1.25) < 256
results['reference_and_disk_grid'] = reference_checks

# Actual finite products on isolating rectangles. No interval certification.
labels = [-3.0, -.00002, 0.0, .00003, .9, 2.0, 20.0]
xj = 0.0
potential = sum(1/(1+(t-xj)**2) for t in labels)
K = max(1.0, potential)
eps = 1/(100*K)
blocks = []
for t in labels:
    if blocks and t-blocks[-1][-1] < eps:
        blocks[-1].append(t)
    else:
        blocks.append([t])
boundary_samples = 0
minimum_slack = float('inf')
for block in blocks:
    # Only the central block belongs to this good cell.
    if not any(abs(t-xj) <= 1 for t in block):
        continue
    if max(abs(t-xj) for t in block) > 2:
        continue
    left, right = block[0]-eps/3, block[-1]+eps/3
    low, high = 1-eps/3, 1+eps/3
    for k in range(101):
        q = k/100
        for z in [complex(left+(right-left)*q, low),
                  complex(left+(right-left)*q, high),
                  complex(left, low+(high-low)*q),
                  complex(right, low+(high-low)*q)]:
            assert min(abs(z-complex(t, 1)) for t in labels) >= eps/3-1e-14
            log_mod = sum(math.log(abs((z-t-1j)/(z-t+1j))) for t in labels)
            lower = -64*K*math.log(64/eps)
            assert log_mod >= lower
            minimum_slack = min(minimum_slack, log_mod-lower)
            boundary_samples += 1
results['local_rectangle_samples'] = {'count': boundary_samples, 'minimum_log_slack': minimum_slack}

# Direct quadrature of the classical cosine witness, compared with Euler identity.
root2 = math.sqrt(2)
A = 1/(root2*math.sin(1/root2))
n = 1200
step = 1/n
vs = [-.5+(j+.5)*step for j in range(n)]
hs = [A*math.cos(root2*v) for v in vs]
mass = sum(hs)*step
h2 = sum(h*h for h in hs)*step
# O(n) evaluation of sum |v-w| h(v)h(w) via prefix masses and moments.
prefix_mass = prefix_moment = double = 0.0
for v, h in zip(vs, hs):
    double += 2*h*(v*prefix_mass-prefix_moment)*step
    prefix_mass += h*step
    prefix_moment += v*h*step
J_numeric = h2+double
J_exact_expression = .5+math.cos(1/root2)/(root2*math.sin(1/root2))
assert abs(mass-1) < 1e-7
assert abs(J_numeric-J_exact_expression) < 1e-6
ceiling = (J_exact_expression-1)/2
assert 0 < ceiling < 1/6
results['classical_witness_float'] = {
    'mass': mass, 'J_quadrature': J_numeric,
    'J_formula': J_exact_expression, 'C0_ceiling': ceiling,
    'Fejer_ceiling': 1/6,
}

for s in [1e4, 1e5, 1e6, 1e8]:
    K = s/(256*math.log(s+64))
    eps = 1/(100*K)
    assert K >= 1
    assert 64*K*math.log(64/eps) < s
results['explicit_radius_parameter_checks'] = 4
results['evidence_grade'] = 'exact rational fixtures plus finite floating controls; not analytic or kernel verification'
print(json.dumps(results, indent=2, sort_keys=True))
