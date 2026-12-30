#!/usr/bin/env python3
"""Bounded stdlib checks. Decimal numerics are not interval enclosures."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
import resource
import math

resource.setrlimit(resource.RLIMIT_AS, (600 * 1024**2, 600 * 1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (40, 40))


def mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def deriv(a):
    return [i*a[i] for i in range(1, len(a))] or [F(0)]


def ev(a, x):
    ans = F(0)
    for c in reversed(a):
        ans = ans*x+c
    return ans


def exact_checks(roots, h):
    num, den = [F(1)], [F(1)]
    for r in roots:
        num = mul(num, [r*r, -2*r, F(1)])
        den = mul(den, [r*r+h*h, -2*r, F(1)])
    for t in [F(-13, 7), F(11, 13), F(29, 11)]:
        if t in roots:
            continue
        n, q = ev(num, t), ev(den, t)
        n1, q1 = ev(deriv(num), t), ev(deriv(den), t)
        n2, q2 = ev(deriv(deriv(num)), t), ev(deriv(deriv(den)), t)
        first = (n1/n-q1/q)/2
        second = (n2/n-(n1/n)**2-q2/q+(q1/q)**2)/2
        target1 = sum((h*h/((t-r)*((t-r)**2+h*h)) for r in roots), F(0))
        target2 = -sum((h*h*(3*(t-r)**2+h*h)/((t-r)**2*((t-r)**2+h*h)**2) for r in roots), F(0))
        assert first == target1
        assert second == target2 < 0
        assert 0 < n/q < 1
    return len(num)-1


def dec(x):
    x = F(x)
    return D(x.numerator)/D(x.denominator)


def run(name, roots, h, p, left, right):
    roots = [F(r) for r in roots]
    h, p, left, right = map(F, (h, p, left, right))
    degree = exact_checks(roots, h)
    rr, hh, pp, aa, bb = [dec(r) for r in roots], dec(h), dec(p), dec(left), dec(right)
    sites = sorted(set(rr))

    def slope(t):
        return sum((hh*hh/((t-r)*((t-r)**2+hh*hh)) for r in rr), D(0))

    def logf(t):
        if t in sites:
            return None
        return -sum(((1+hh*hh/(t-r)**2).ln()/2 for r in rr), D(0))

    def g(t):
        val = logf(t)
        return D(0) if val is None else (pp*val).exp()

    peaks = []
    for a, b in zip(sites, sites[1:]):
        lo, hi = a, b
        for _ in range(240):
            mid = (lo+hi)/2
            s = slope(mid)
            if s > 0:
                lo = mid
            else:
                hi = mid
        peaks.append(((lo+hi)/2, g((lo+hi)/2)))

    inner = [s for s in sites if aa < s < bb]
    complete = [(x, v) for x, v in peaks if aa < x < bb and
                any(a < x < b for a, b in zip(inner, inner[1:]))]
    # Partition by roots and all stationary points, not uniform quadrature.
    knots = sorted(set([aa, bb]+inner+[x for x, _ in peaks if aa < x < bb]))
    values = [g(t) for t in knots]
    vp = sum((abs(a-b) for a, b in zip(values, values[1:])), D(0))/2
    gap_sum = sum((v for _, v in complete), D(0))
    edge = vp-gap_sum
    count = len(inner)
    n = sum(aa < r < bb for r in rr)
    simple = sum(rr.count(s) == 1 for s in inner)
    eps = D('1e-65')
    assert -eps <= edge <= 2+eps
    boundary = 1-(g(aa)+g(bb))/2
    assert vp <= count+boundary+eps
    assert simple >= 2*count-n
    assert D(simple) >= 2*vp-n-2*boundary-eps
    midpoint_sum = sum((g((a+b)/2) for a, b in zip(inner, inner[1:])), D(0))
    assert gap_sum+eps >= midpoint_sum
    for a, b in zip(inner, inner[1:]):
        peak = next(v for x, v in peaks if a < x < b)
        A = -logf((a+b)/2)
        assert peak+eps >= (-pp*A).exp()
        assert slope(a+(b-a)*D('1e-20')) > 0
        assert slope(b-(b-a)*D('1e-20')) < 0
    # Independent elementary antiderivative, using floats only for this check.
    hf = float(h)
    def primitive(x):
        if x == 0:
            return 0.0
        return x*math.log1p((hf/x)**2)/2+hf*math.atan(x/hf)
    integral = sum(primitive(float(right-r))-primitive(float(left-r)) for r in roots)
    assert 0 <= integral <= len(roots)*math.pi*hf+1e-12
    cutoff = D('0.1')
    short = sum(b-a < cutoff for a, b in zip(inner, inner[1:]))
    average_lower = max(0, count-1)-short-float(pp/cutoff)*integral
    assert float(vp)+1e-12 >= average_lower
    print('  averaged_cutoff=0.1 J=', format(integral, '.12f'),
          'averaged_lower=', format(average_lower, '.12f'))
    grid_values = [g(aa+(bb-aa)*D(i)/1000) for i in range(1001)]
    grid_tv = sum((abs(a-b) for a, b in zip(grid_values, grid_values[1:])), D(0))/2
    assert grid_tv <= vp+eps
    print(name, 'h=', h, 'p=', p, 'degree=', degree)
    print('  N=', n, 'D=', count, 'S=', simple,
          'V_p=', format(vp, '.16f'), 'edge=', format(edge, '.16f'))
    print('  internal_peak_sum=', format(gap_sum, '.16f'),
          'midpoint_lower=', format(midpoint_sum, '.16f'))
    print('  repeated_fraction=', F(n-simple, n) if n else 'NA',
          'variation_upper=', format(min(D(1), 2*(1-(vp-boundary)/n)), '.16f') if n else 'NA')
    print('  uniform_1000_panels_half_TV=', format(grid_tv, '.16f'))
    return vp, peaks


with localcontext() as ctx:
    ctx.prec = 115
    baseline = ['-2', '-1', '0', '0', '1/1000000000000', '1', '2', '3']
    run('baseline_repetition_and_tiny_gap', baseline, '2/5', '1/20', '-3/2', '5/2')
    tiny = F(1, 10**40)
    roots = [F(-2), F(-1), F(0), tiny, F(1), F(1), F(1), F(2), F(3)]
    _, peaks = run('changed_width_power_multiplicity_edges', roots, '3/7', '1/1000000', '-7/5', '11/5')
    tiny_peak = next(v for x, v in peaks if 0 < x < dec(tiny))
    assert tiny_peak > D('.999')
    print('  changed tiny gap=1e-40, weighted peak=', format(tiny_peak, '.16f'))
    run('zero_internal_sites_edge_only', baseline, '1/3', '2/3', '11/10', '19/10')
    run('endpoint_roots_excluded', baseline, '1/2', '1/3', '-1', '2')
    print('PASS: exact rational derivative identities and sign; Decimal peak, exponent, midpoint and edge checks.')
    print('Limits: finite products only; Decimal arithmetic has no outward rounding; no actual zeta integral or uniform spacing bound was computed.')
