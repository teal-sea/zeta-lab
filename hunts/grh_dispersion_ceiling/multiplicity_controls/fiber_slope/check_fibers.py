#!/usr/bin/env python3
"""Light finite diagnostics, not interval certificates or asymptotic tests."""
import json
from fractions import Fraction as F
import mpmath as mp

mp.mp.dps = 35

def xi(z):
    s = mp.mpf('0.5') + 1j*z
    return s*(s-1)*mp.power(mp.pi, -s/2)*mp.gamma(s/2)*mp.zeta(s)/2

a = mp.im(mp.zetazero(1))
b = mp.mpf('0.25')
z0 = a+1j*b

def B(z):
    return xi(z-1j*b)/xi(z+1j*b)

v = mp.diff(B, z0)
# The squared and cubed controls use actual Xi values but are NOT zeta itself.
# Solve the base inverse for every p-th root of the target fiber value.
def mean_log_derivative(p, radius):
    total = mp.mpf(0)
    worst = mp.mpf(0)
    for k in range(8):
        theta = 2*mp.pi*(mp.mpf(k)+mp.mpf('0.25'))/8
        w = radius*mp.exp(1j*theta)
        fiber = mp.mpf(0)
        for j in range(p):
            u = mp.power(radius, mp.mpf(1)/p)*mp.exp(1j*(theta+2*mp.pi*j)/p)
            seed = z0+u/v
            z = mp.findroot(lambda x: B(x)-u, (seed, seed+mp.mpf('1e-8')), solver='secant', maxsteps=15, tol=mp.mpf('1e-30'))
            dz = p*B(z)**(p-1)*mp.diff(B,z)
            fiber += mp.log(abs(dz))
            worst = max(worst, abs(B(z)**p-w))
        total += fiber/8
    return total, worst

rows=[]
for p in (1,2,3):
    r=mp.mpf('1e-9'); R=mp.mpf('1e-6')
    lo,e1=mean_log_derivative(p,r)
    hi,e2=mean_log_derivative(p,R)
    slope=(hi-lo)/mp.log(R/r)
    assert abs(slope-(p-1)) < mp.mpf('1e-12'), 'fiber slope'
    rows.append({'power':p,'mean_slope':mp.nstr(slope,24),'expected_atom':p-1,'max_fiber_residual':mp.nstr(max(e1,e2),8)})

# Exact restricted arithmetic calculation, with an adverse bandwidth control.
lambdas=[F(1,4),F(1,2),F(3,4),F(99,100),F(1)]
costs=[(1/x+x/3-1)/2 for x in lambdas]
assert all(x>=F(1,6) for x in costs)
assert all(costs[i]>costs[i+1] for i in range(len(costs)-1))
assert costs[-1]==F(1,6)
# A frequency beyond the proven support would spuriously improve this cost.
x=F(3,2)
assert (1/x+x/3-1)/2<F(1,6)
rejected=[]
try:
    assert x<=1, 'Montgomery support'
except AssertionError:
    rejected.append('out-of-support bandwidth 3/2')
try:
    assert abs(mp.mpf(rows[1]['mean_slope']))<mp.mpf('1e-12'), 'false zero-atom cancellation'
except AssertionError:
    rejected.append('harmonic subtraction erases squared-Xi tie atom')
assert len(rejected)==2
# Exact cluster charging and sharpness: doubles attain the factor two.
checks=0
for q in range(1,101):
    assert q*(q-1)>=2*(q-1)
    assert (q*(q-1)==2*(q-1))==(q in (1,2))
    checks+=1
# Positive pair-measure obstruction with a genuine exact-tie atom.
a_tie=F(1,100000)
assert -1+F(869,12)*10/F(10000)<0
assert a_tie*9<F(1,7500)
for alpha in [F(i,100) for i in range(-100,101)]:
    g1hat=max(F(0),1-abs(alpha))
    g2hat=max(F(0),1-abs(alpha)/2)/2
    assert 4*g2hat-g1hat==1
    assert abs(alpha-3)>F(1,4) and abs(alpha+3)>F(1,4)
print(json.dumps({'positive_pair_measure_tie_atom':str(a_tie),'exact_band_checks':201,'mpmath_version':mp.__version__,'decimal_precision':mp.mp.dps,'first_ordinate':mp.nstr(a,28),'shift_b':str(b),'r':'1e-9','R':'1e-6','angular_nodes':8,'actual_Xi_and_power_controls':rows,'exact_Fejer_costs':[{'lambda':str(x),'branching_price':str(y)} for x,y in zip(lambdas,costs)],'exact_cluster_checks':checks,'adverse_controls_rejected':rejected,'caveat':'Floating inverse fibers, no enclosures, no high-height or RH verification.'},indent=2))
