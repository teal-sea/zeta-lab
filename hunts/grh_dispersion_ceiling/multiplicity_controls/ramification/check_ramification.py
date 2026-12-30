"""Finite algebra and floating monodromy checks; no zero data or dependencies."""
from fractions import Fraction as F
import cmath
import json
import math


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def parameters(u):
    return 2*u/(1-u*u), (1+u*u)/(1-u*u), u*u


def check_case(name, u, r, expected):
    b = F(1)
    d, s, rho = parameters(u)
    require(s*s == b*b+d*d, 'rational critical height')
    require(rho == (s-b)/(s+b), 'critical value')
    require(F(0) < r < 1 and r != rho, 'loop hits critical value or degree loss')
    # Delta/4 = d^2(1-w)^2 - 4b^2w. Exact Rouche guards.
    constant = d*d
    linear = (2*d*d+4*b*b)*r
    quadratic = d*d*r*r
    if constant > linear+quadratic:
        exact_winding = 0
        margin = constant-linear-quadratic
    elif linear > constant+quadratic:
        exact_winding = 1
        margin = linear-constant-quadratic
    else:
        raise AssertionError('Rouche guard inconclusive')
    require(exact_winding == expected, 'wrong exact winding')
    # All coefficients are rational. Independently factor Delta/4 when d != 0.
    if d:
        require(d*d*(rho+1/rho) == 2*d*d+4, 'discriminant factorization')
    steps = 2048
    dd, rr = float(d), float(r)
    def roots(w):
        disc = 4*(dd*dd*(1-w)**2-4*w)
        q = cmath.sqrt(disc)
        return [(2j*(1+w)+q)/(2*(1-w)),
                (2j*(1+w)-q)/(2*(1-w))], disc
    first, delta0 = roots(rr)
    current = first[:]
    prev_delta = delta0
    phase = 0.0
    max_residual = 0.0
    min_gap = abs(first[0]-first[1])
    max_step_ratio = 0.0
    for k in range(1, steps+1):
        # Force the endpoint to be exactly the initial complex parameter.
        w = complex(rr) if k == steps else rr*cmath.exp(2j*math.pi*k/steps)
        candidates, delta = roots(w)
        if sum(abs(candidates[j]-current[j]) for j in range(2)) > sum(abs(candidates[1-j]-current[j]) for j in range(2)):
            candidates.reverse()
        gap = abs(candidates[0]-candidates[1])
        max_step_ratio = max(max_step_ratio, max(abs(candidates[j]-current[j]) for j in range(2))/min(gap, min_gap))
        min_gap = min(min_gap, gap)
        current = candidates
        phase += cmath.phase(delta/prev_delta)
        prev_delta = delta
        for z in current:
            residual = (1-w)*z*z-2j*(1+w)*z-(1+dd*dd)*(1-w)
            max_residual = max(max_residual, abs(residual))
    winding = round(phase/(2*math.pi))
    perm = [min(range(2), key=lambda j: abs(z-first[j])) for z in current]
    require(winding == exact_winding, 'numerical winding disagrees')
    require(perm == ([0, 1] if expected == 0 else [1, 0]), 'continuation disagrees')
    require(max_residual < 1e-12 and max_step_ratio < 0.05, 'continuation endpoint/step guard')
    require(max(min(abs(z-a) for a in first) for z in current) < 1e-12, 'endpoint failed')
    return dict(name=name, d=str(d), radius=str(r), transition_radius=str(rho),
                exact_winding=exact_winding, permutation=perm,
                rouche_margin=str(margin), min_sheet_gap=min_gap,
                max_step_over_min_gap=max_step_ratio, max_equation_residual=max_residual)


def main():
    # Pure rational checks of the transition scale and critical boundary gap.
    for u in [F(1, 10), F(1, 1000), F(1, 1000000)]:
        d, s, rho = parameters(u)
        require(s-1 == d*d/(s+1), 'boundary height gap')
        require(rho == d*d/(s+1)**2, 'transition scale')
        require(F(1, 5) < rho/(d*d) < F(1, 4), 'quadratic scale bracket')
    cases = [
        ('exact double', F(0), F(1, 100000000), 1),
        ('tiny split below', F(1, 1000), F(1, 4000000), 0),
        ('tiny split above', F(1, 1000), F(1, 250000), 1),
        ('tinier split below', F(1, 1000000), F(1, 4000000000000), 0),
        ('tinier split above', F(1, 1000000), F(1, 250000000000), 1),
        ('same fixed radius double', F(0), F(1, 10000), 1),
        ('same fixed radius tiny split', F(1, 1000), F(1, 10000), 1),
        ('changed separation control', F(1, 10), F(1, 10000), 0),
    ]
    results = [check_case(*args) for args in cases]
    rejected = []
    for name, u, radius, expected in [
        ('critical endpoint', F(1, 1000), F(1, 1000000), 0),
        ('degree loss at infinity', F(1, 1000), F(1), 0),
        ('wrong permutation lesion', F(1, 1000), F(1, 4000000), 1),
    ]:
        try:
            check_case(name, u, radius, expected)
        except AssertionError as error:
            rejected.append(dict(name=name, reason=str(error)))
        else:
            raise AssertionError('negative control survived: '+name)
    print(json.dumps(dict(cases=results, rejected_controls=rejected,
                         status='PASS: 8 continuation cases, 3 rejected controls; floating replay plus exact rational Rouche guards'), indent=2))


if __name__ == '__main__':
    main()
