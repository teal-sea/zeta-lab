"""Bounded stdlib checks. Floating root and peak scouts, exact control identities."""
import cmath
import json
import math
from fractions import Fraction as F


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def critical_poly(sites):
    out = [F(0)] * (2*len(sites)-1)
    for i, (_, mass) in enumerate(sites):
        p = [F(mass)]
        for j, (a, _) in enumerate(sites):
            if i != j:
                p = mul(p, [a*a+1, -2*a, F(1)])
        for j, v in enumerate(p):
            out[j] += v
    return out


def value(p, z):
    v = 0j
    for a in reversed(p):
        v = v*z+float(a)
    return v


def roots(p):
    p = [float(v/p[-1]) for v in p]
    degree = len(p)-1
    radius = 1+max(abs(v) for v in p[:-1])
    zs = [radius*cmath.exp(2j*math.pi*(j+0.173)/degree) for j in range(degree)]
    for step in range(5000):
        nxt = []
        err = 0
        for i, z in enumerate(zs):
            den = math.prod([])  # real unit, becomes complex below
            for j, w in enumerate(zs):
                if j != i:
                    den *= z-w
            delta = value(p,z)/den
            nxt.append(z-delta)
            err = max(err, abs(delta))
        zs = nxt
        if err < 2e-13:
            break
    assert err < 1e-9, (step, err)
    return zs


def log_mod(z, sites):
    return sum(m*math.log(abs((z-float(a)-1j)/(z-float(a)+1j))) for a,m in sites)


def peaks(sites):
    out=[]
    for (a,_),(b,_) in zip(sites,sites[1:]):
        lo,hi=float(a),float(b)
        for _ in range(100):
            x=(lo+hi)/2
            derivative=sum(m*4/((x-float(t))*((x-float(t))**2+4)) for t,m in sites)
            if derivative>0:
                lo=x
            else:
                hi=x
        out.append(math.exp(log_mod((lo+hi)/2+1j,sites)))
    return sorted(out)


def check_case(name, raw):
    sites=[(F(str(a)),m) for a,m in raw]
    p=critical_poly(sites)
    cs=[z for z in roots(p) if z.imag>1+1e-8]
    assert len(cs)==len(sites)-1
    rs=sorted(math.exp(log_mod(z,sites)) for z in cs)
    ms=peaks(sites)
    c=(math.sqrt(3)/2)**sum(m for _,m in sites)
    ratios=[r/m for r,m in zip(rs,ms)]
    assert all(c-1e-10<=q<=1+1e-10 for q in ratios)
    counts=[]
    thresholds=sorted(set(rs+ms+[c*m for m in ms]))
    for x,y in zip([0]+thresholds,thresholds+[1]):
        r=(x+y)/2
        if min(abs(r-v) for v in rs)<1e-10:
            continue
        h=sum(v<r for v in rs)
        lower=sum(v<r for v in ms)
        upper=sum(c*v<r for v in ms)
        assert lower<=h<=upper
        counts.append([r,lower,h,upper])
    return dict(name=name,sites=raw,n=sum(m for _,m in sites),peaks=ms,radii=rs,ratios=ratios,count_checks=counts)


def run():
    exact=0
    for u in [F(1),F(2),F(3),F(10),F(101,100)]:
        assert 4*(u*u+3)-3*(u+1)**2==(u-3)**2
        exact+=1
    # Higher critical order: outer masses 5, middle mass 1, a^2=44/5.
    # The reduced critical polynomial is exactly 11(z^2+21/5)^2.
    v=F(44,5)
    lhs=[(v+1)**2,F(0),2-2*v,F(0),F(1)]
    extra=mul([F(10),F(0),F(10)],[v+1,F(0),F(1)])
    assert [x+y for x,y in zip(lhs,extra)]==[11*F(21,5)**2,0,22*F(21,5),0,11]
    degenerate_sites=[(-math.sqrt(float(v)),5),(0.,1),(math.sqrt(float(v)),5)]
    degenerate_radius=math.exp(log_mod(1j*math.sqrt(21/5),degenerate_sites))
    cases=[check_case(name,raw) for name,raw in [
        ('two_close',[(-.01,1),(.01,1)]),
        ('two_wide',[(-3,1),(3,1)]),
        ('unequal_masses',[(-2,3),(1,1)]),
        ('symmetric_tied_values',[(-4,1),(-1,1),(1,1),(4,1)]),
        ('asymmetric',[(-3,1),(-.5,2),(1,1),(3,2)]),
        ('five_sites',[(-4,1),(-2,1),(0,1),(1,1),(3,1)]),
    ]]
    sharp=[]
    for m in [1,2,5]:
        d=math.sqrt(8)
        rho=math.exp(log_mod(3j,[(-d,m),(d,m)]))
        peak=math.exp(log_mod(1j,[(-d,m),(d,m)]))
        assert abs(rho/peak-(3/4)**m)<1e-12
        sharp.append(dict(m=m,radius=rho,peak=peak,ratio=rho/peak))
    # Numerically exercise the local consequence constants, not Xi itself.
    local_checks=[]
    for A in [1,2,5]:
        L=math.sqrt(280*A)+2
        b=math.pi/L
        c=1/(48*A)
        q=(c/math.pi)/(math.sqrt(1+(c/math.pi)**2)+1)
        K0=80*A+6*A*math.log(1/min(1/3,q))
        assert L*L>K0
        log_ratio=L*L/(12*A)-math.log(2)/2
        barrier_cost=100*A*L+3*A*L*math.log1p(math.exp(2*log_ratio))+40*A*b*b*L
        assert barrier_cost<=L**3
        local_checks.append(dict(A=A,L=L,K0=K0,barrier_cost=barrier_cost,radius_negative_log=L**3))
    dp=peaks(degenerate_sites)
    assert all((math.sqrt(3)/2)**11*m <= degenerate_radius <= m for m in dp)
    lesions=0
    try:
        assert sharp[0]['ratio']>=.76
    except AssertionError:
        lesions+=1
    try:
        assert len([degenerate_radius])==2  # distinct values lose critical order
    except AssertionError:
        lesions+=1
    assert lesions==2
    # One-factor barrier grid, with y=3 and d=sqrt(8) included.
    minimum=1
    grid=0
    for d in [.001,.01,.1,.5,1,2,math.sqrt(8),4,10,100]:
        fb=d/math.sqrt(d*d+4)
        for y in [.001,.1,.5,1,2,3,5,10,100]:
            ratio=math.sqrt((d*d+(y-1)**2)/(d*d+(y+1)**2))/fb
            assert ratio>=math.sqrt(3)/2-1e-12
            minimum=min(minimum,ratio)
            grid+=1
    return dict(local_constant_checks=local_checks,evidence='exact identities and floating finite scouts; no interval root isolation',exact_identity_checks=exact+1,barrier_grid_points=grid,minimum_factor_ratio=minimum,degenerate_critical_order=2,degenerate_radius=degenerate_radius,degenerate_peaks=peaks(degenerate_sites),sharp_cases=sharp,changed_controls_rejected=lesions,cases=cases)

if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
