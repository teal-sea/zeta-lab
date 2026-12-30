#!/usr/bin/env python3
"""Light stdlib scouts and exact exponent checks, not zeta computations."""
import json
import math
from fractions import Fraction as F


def ratio(t, roots, H, h):
    return math.exp(sum(0.5 * math.log(((t-g)**2+H*H)/((t-g)**2+h*h)) for g in roots))


def detector(roots, H, h, p):
    bad = [i for i,g in enumerate(roots) if any(i != j and abs(g-v) <= h for j,v in enumerate(roots))]
    r = H/(math.sqrt(5)*h)
    assert r**p >= 2
    margin = float('inf')
    active = 0
    for j in range(12001):
        t = -3 + j/2000
        k = sum(abs(t-roots[i]) <= h for i in bad)
        if k:
            active += 1
            margin = min(margin, 2*r**(-2*p)*ratio(t,roots,H,h)**p/k)
    assert margin >= 1-1e-12
    return {'labels':len(roots),'bad_labels':len(bad),'active_grid_points':active,'minimum_detector_ratio':margin if active else None}


def midpoint_integral(fn, lo, hi, n=100000):
    dx=(hi-lo)/n
    return dx*sum(fn(lo+(j+0.5)*dx) for j in range(n))

p=F(3,4)
r=F(5,4)
s=r/(r-1)
D=p*p*(r+s)/4
assert D == F(225,256)
assert p*r/2 == F(15,32) < F(1,2)
assert 2*p-1 == F(1,2)
assert F(1,4) == 1-2*F(3,8)
assert F(-1,2) == 1-2*F(3,4)
controls={
 'isolated_doubles':detector([-1,-1,1,1],1,0.01,0.75),
 'overlapping_dense_block':detector([-0.008,-0.004,0,0,0.004,0.008,1],1,0.01,0.75),
 'separated_simple':detector([-2,-1,0,1,2],1,0.01,0.75),
}
# Fixed polynomial, an actual double plus a separate double. On t in [-h,h]
# the double factor alone makes the integral at least const * h^(1-2p).
rows=[]
for h in [0.02,0.01,0.005]:
    for pp in [0.375,0.5,0.75]:
        val=midpoint_integral(lambda t:ratio(t,[0,0,1,1],1,h)**pp,-h,h,10000)
        rows.append({'h':h,'p':pp,'double_window_integral':val,'rescaled':val/h**(1-2*pp)})
# Deliberate adverse omission of occupancy from a capped detector.
h=0.01
rr=1/(math.sqrt(5)*h)
cap=rr**1.5
bad_claim_rhs=2*rr**(-1.5)*min(ratio(0,[0]*6,1,h)**0.75,cap)
assert 6 > bad_claim_rhs
# Below the double threshold, a fixed double produces no divergent local moment.
assert rows[6]['double_window_integral'] < rows[0]['double_window_integral']
assert rows[8]['double_window_integral'] > rows[2]['double_window_integral']
print(json.dumps({'evidence':'finite floating scouts plus exact rational exponent checks; not interval or zeta verification',
 'controls':controls,'exponents':{'p':str(p),'holder_r':str(r),'holder_s':str(s),'negative_k':str(p*r/2),'log_loss_D':str(D),'scale_gain':str(2*p-1)},
 'changed_double_exponent':rows,'adverse_capped_pointwise':{'active_labels':6,'false_rhs':bad_claim_rhs,'rejected':True},
 'assertions':'passed'},indent=2))
