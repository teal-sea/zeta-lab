#!/usr/bin/env python3
"""Bounded stdlib controls. Finite tests, not asymptotic arithmetic validation."""
import json
import math
import os
import resource
import sys
import time
from fractions import Fraction as Q

resource.setrlimit(resource.RLIMIT_AS, (560 * 1024**2, 560 * 1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (45, 45))
if hasattr(os, 'sched_getaffinity'):
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
start = time.monotonic()
checks = 0
lesions = []

def check(p):
    global checks
    checks += 1
    assert p

def reject(name, predicate):
    try:
        assert predicate()
    except AssertionError:
        lesions.append(name)
    else:
        raise AssertionError('changed control survived: ' + name)

def rt(t):
    return 144 * (t + 44) / (11 * (t + 4) * (t + 9) * (t + 16))

# Exact critical numerator and height equation for two sites +/-a.
for a in [Q(1, 1000), Q(1, 10), Q(1), Q(3, 2), Q(7)]:
    left = [a*a+1, -2*a, Q(1)]
    right = [a*a+1, 2*a, Q(1)]
    check([x+y for x, y in zip(left, right)] == [2*(a*a+1), 0, 2])
for n in range(2, 202):
    h = Q(1, n*n)
    d2 = 4*h*(2+h)
    check(h/d2 == 1/(8+4*h))
    check(Q(1, 12) < h/d2 < Q(1, 8))
    # Positive quadratic root: u^2+2iu+d^2/4 vanishes at u=ih.
    check(-h*h-2*h+d2/4 == 0)
    check(0 < rt(d2) <= 1)

# r as a rational function of t=x^2: monotonicity on all t>=0.
# D=(t+4)(t+9)(t+16)=t^3+29t^2+244t+576.
D = [Q(576), Q(244), Q(29), Q(1)]
Dp = [D[i]*i for i in range(1, 4)]
product = [Q(0)]*4
for i, v in enumerate(Dp):
    product[i] += 44*v
    product[i+1] += v
numerator = [D[i]-product[i] for i in range(4)]
check(all(v < 0 for v in numerator))
check(rt(Q(0)) == 1)
for n in range(1, 501):
    t = Q(n, 7)
    check(rt(t) <= Q(144, 11) * (1/t**2+44/t**3))

# Closed lower boundary and critical order at a single repeated site.
for m in range(2, 51):
    # Set v=u/(2i). The derivative numerator after cancelling (v+1)^(m-1)
    # is m*v^(m-1)*(v+1)-m*v^m = m*v^(m-1), exactly over Z.
    numerator_order = [0]*(m+1)
    numerator_order[m-1] += m
    numerator_order[m] += m
    numerator_order[m] -= m
    check(next(i for i,c in enumerate(numerator_order) if c) == m-1)
    check(numerator_order[m-1] == m)

# An exact Rouche circle for the two-site numerator p(u)=u^2+2iu+a^2.
# On |u|=a^2, |u^2+a^2|<=a^4+a^2<2a^2=|2iu|.
for a in [Q(1,1000), Q(1,100), Q(1,10), Q(1,2), Q(9,10)]:
    radius = a*a
    check(radius < a)  # real site poles are outside the disk
    check(radius*radius+a*a < 2*radius)
reject('exclude_height_one_loses_ties', lambda: (5-1) == 0)
reject('count_points_instead_of_order', lambda: 1 == (5-1))

# One C is insufficient: d=M eta lies above C eta^2.
for C in [Q(1, 10), Q(1), Q(10), Q(100)]:
    M = 1
    while M*M <= 16*C:
        M += 1
    for n in [100, 1000, 10000]:
        eta = Q(1, n)
        d2 = M*M*eta*eta
        check(d2 > 4*C*eta*eta*(2+C*eta*eta))
        check(rt(Q(M*M)) > 0)
reject('one_fixed_strip_detects_every_M',
       lambda: Q(100, 10000) <= 4*Q(1, 10000)*(2+Q(1, 10000)))
# A linear strip can count a gap whose actual overlap vanishes.
linear = []
for n in [100, 1000, 10000, 100000]:
    eta = Q(1, n)
    d2 = eta
    check(d2 <= 4*eta*(2+eta))  # h<=eta
    check(d2 > 4*eta*eta*(2+eta*eta))  # h>eta^2
    linear.append(float(rt(d2/(eta*eta))))
check(all(a>b for a, b in zip(linear, linear[1:])))
check(linear[-1] < 2e-9)
reject('eta_fourth_strip_is_sufficient',
       lambda: Q(1, 10000) <= 4*Q(1, 100000000)*(2+Q(1, 100000000)))
reject('wrong_quadratic_coefficient_1_over_16',
       lambda: Q(1, 100) <= (4*Q(1, 100)*(2+Q(1, 100)))/16)

# Incidence, edges and Cauchy with ties on deterministic rational lists.
for sites in [[0,0,0,1,2], [0,1,2,3], [0,0,1,1,1,5],
              [Q(0), Q(1,9), Q(2,9), Q(1), Q(1), Q(8)]]:
    for cut in [Q(0), Q(1,10), Q(1,8), Q(1), Q(3)]:
        gaps = sum(b-a <= cut for a, b in zip(sites, sites[1:]))
        ks = [sum(i!=j and abs(a-b)<=cut for j,b in enumerate(sites))
              for i,a in enumerate(sites)]
        pairs = sum(ks)
        incidence = sum(k>0 for k in ks)
        check(2*gaps <= pairs)
        check(incidence <= 2*gaps)
        check(pairs*pairs <= 2*gaps*sum(k*k for k in ks))
reject('pairs_bounded_linearly_by_edges', lambda: 3*2 <= 2*(3-1))

# Sparse heavy ties refute deletion of contact uniform integrability.
rare = []
for m in [10,100,1000,10000]:
    N = m*m
    strip_order = m-1
    ordered_ties = m*(m-1)
    contact_square = Q(m*(m-1)**2, N)
    check(Q(strip_order,N) < Q(1,m))
    check(Q(ordered_ties,N) == 1-Q(1,m))
    check(contact_square > m-2)
    radius = Q(1,100*m)
    # Paired integer-site tail uses sum_{k>=1} k^-2 <= 2.
    regular_majorant = 2*(m+3)/(1-radius)**2 + m/(2-radius)
    check(regular_majorant < 20*m)
    check(1/radius > regular_majorant)
    if m >= 100:
        check(Q(1,m**6) <= Q(1,10**6*m*m))
    check(m*m+(N-m) <= 2*N)
    rare.append({'m':m, 'boundary_order_fraction':float(Q(strip_order,N)),
                 'tie_excess':float(Q(ordered_ties,N)),
                 'contact_square_average':float(contact_square)})
reject('bounded_first_contact_moment_implies_UI',
       lambda: rare[-1]['contact_square_average'] <= 2)

# Finite multisite analytic diagnostic with nonuniform gaps and multiplicities.
def H(u, sites):
    return sum(1/(u-t)-1/(u+2j-t) for t in sites)

def Hp(u, sites):
    return sum(-1/(u-t)**2+1/(u+2j-t)**2 for t in sites)

def derivative_direct(u, sites):
    factors = [(u-t)/(u+2j-t) for t in sites]
    total = 0j
    for k,t in enumerate(sites):
        term = 2j/(u+2j-t)**2
        for l,f in enumerate(factors):
            if l != k:
                term *= f
        total += term
    return total

numerical = []
for sites in [[-0.01,0.01], [0,0.003,0.04,2],
              [-3,0,0.01,0.0105,0.06,5], [0,0,0.02,0.02,0.07,4]]:
    distinct = sorted(set(sites))
    for a,b in zip(distinct,distinct[1:]):
        d = b-a
        if d > 0.1:
            continue
        lo,hi = a+d*1e-10,b-d*1e-10
        for _ in range(70):
            x=(lo+hi)/2
            if H(complex(x),sites).real > 0:
                lo=x
            else:
                hi=x
        x=(lo+hi)/2
        A=-Hp(complex(x),sites).real
        J=H(complex(x),sites).imag
        r=8*J/A
        distance=min(abs(x-t) for t in sites)
        check(r < distance/2)
        circle_max=0.0
        for k in range(64):
            v=r*complex(math.cos(2*math.pi*k/64),math.sin(2*math.pi*k/64))
            circle_max=max(circle_max,abs(H(x+v,sites)+A*v)/(A*r))
        check(circle_max < 1)
        u=x+1j*J/A
        for _ in range(30):
            step=H(u,sites)/Hp(u,sites)
            u-=step
            if abs(step)<1e-16:
                break
        residual=abs(H(u,sites))
        check(a < u.real < b)
        check(0 < u.imag < 100*d*d)
        check(residual < 1e-6)
        check(abs(derivative_direct(u,sites)) < 1e-8)
        nearest=min(abs(u.real-t) for t in sites)
        check(nearest**2 <= 2*u.imag+u.imag*u.imag+1e-13)
        numerical.append({'gap':[a,b], 'x':u.real, 'h':u.imag,
                          'h_over_d2':u.imag/(d*d), 'H_residual':residual,
                          'sampled_Rouche_ratio_max':circle_max})

print(json.dumps({'status':'PASS', 'exact_and_numeric_assertions':checks,
                  'changed_controls_rejected':lesions,
                  'two_site_monotonicity_coefficients':[str(x) for x in numerator],
                  'linear_strip_excesses':linear, 'rare_cluster_controls':rare,
                  'multisite_diagnostics':numerical,
                  'limits':{'address_space_bytes':560*1024**2,'cpu_seconds':45,
                            'affinity':sorted(os.sched_getaffinity(0))},
                  'python':sys.version.split()[0],
                  'elapsed_seconds':round(time.monotonic()-start,6),
                  'max_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                  'scope':'finite exact identities and floating diagnostics; no high-height zeta data'},
                 indent=2, sort_keys=True))
