#!/usr/bin/env python3
"""Exact directed integer intervals. No source archive is executed."""
from fractions import Fraction as Q
import json, math, sys
S = 10**65
class I:
    def __init__(self,a,b=None,raw=False):
        if raw: self.a,self.b=a,b
        else:
            a=Q(a); b=a if b is None else Q(b)
            self.a=a.numerator*S//a.denominator
            self.b=-((-b.numerator*S)//b.denominator)
    def __add__(x,y):
        y=cv(y); return I(x.a+y.a,x.b+y.b,True)
    __radd__=__add__
    def __neg__(x): return I(-x.b,-x.a,True)
    def __sub__(x,y): return x+-cv(y)
    def __rsub__(x,y): return cv(y)+-x
    def __mul__(x,y):
        y=cv(y); v=[x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b]
        return I(min(v)//S,-((-max(v))//S),True)
    __rmul__=__mul__
    def __truediv__(x,y):
        y=cv(y); assert y.a*y.b>0
        return x*I(S*S//y.b,-((-S*S)//y.a),True)
    def abslo(x): return max(x.a,-x.b,0)
def cv(x): return x if isinstance(x,I) else I(x)
def atan_bounds(q,n=100):
    z=Q(1,q); v=sum(((-1)**j*z**(2*j+1)/Q(2*j+1) for j in range(n)),Q(0))
    e=z**(2*n+1)/Q(2*n+1)
    return I(v-e,v+e)
PI=16*atan_bounds(5)-4*atan_bounds(239)
assert PI.a>I(Q(314159265358979323846,10**20)).a
assert PI.b<I(Q(314159265358979323847,10**20)).b
C=[Q(1),-Q(4639,25000),Q(6847,100000),-Q(2811,100000),Q(1861,100000),-Q(67,5000),Q(13,1250)]
GMIN=1-sum(map(abs,C[1:])); assert GMIN>Q(1,2)

def trig(t):
    # Argument reduction uses an integer chosen arbitrarily from the midpoint.
    n=(t.a+t.b+2*PI.a)//(4*PI.a)
    u=t-2*n*PI
    assert max(abs(u.a),abs(u.b))<4*S
    u2=u*u
    sn=I(Q((-1)**44,math.factorial(89)))
    cs=I(Q((-1)**44,math.factorial(88)))
    for j in reversed(range(44)):
        sn=I(Q((-1)**j,math.factorial(2*j+1)))+u2*sn
        cs=I(Q((-1)**j,math.factorial(2*j)))+u2*cs
    # Taylor remainders for |u|<4, through degrees 89 and 88.
    es=Q(4**90,math.factorial(90)); ec=Q(4**89,math.factorial(89))
    return u*sn+I(-es,es),cs+I(-ec,ec)

def f(x, jet=False):
    # integral_{-1/2}^{1/2} g(z) exp(2 pi i x z) dz
    t=PI*x; sn,cs=trig(t)
    j=[sn/t,sn/(t*t)-cs/t]
    for l in range(1,12): j.append((2*l+1)*j[-1]/t-j[-2])
    value=sum((C[m]*(-1)**m*j[2*m] for m in range(7)),I(0))
    if not jet: return value
    deriv=-j[1]
    for m in range(1,7):
        l=2*m
        deriv=deriv+C[m]*(-1)**m*(j[l-1]-(l+1)*j[l]/t)
    return value,PI*deriv

def certify(A=16,eta=Q(1,10**6),depth=18):
    todo=[(Q(j,8),Q(j+1,8),0) for j in range(4,8*A)]; holes=[]; count=0
    while todo:
        a,b,d=todo.pop(); count+=1
        m=(a+b)/2; r=(b-a)/2
        v,dv=f(I(m),True)
        # |f''| <= (pi^2/3) sum |C_m| < 6.
        assert Q(10,3)*sum(map(abs,C))<6
        v=v+dv*I(-r,r)+I(-3*r*r,3*r*r)
        if v.abslo()>=I(eta).b: continue
        if d==depth: holes.append((a,b)); continue
        m=(a+b)/2; todo.extend([(a,m,d+1),(m,b,d+1)])
        assert count<150000, 'bounded certificate budget exceeded'
    holes.sort(); merged=[]
    for a,b in holes:
        if merged and a<=merged[-1][1]: merged[-1]=(merged[-1][0],b)
        else: merged.append((a,b))
    # Every possible small-value location is in this finite union.
    # Test all sums of two components by direct interval evaluation, not a grid.
    margins=[]
    for a,b in merged:
        for c,d in merged:
            if a+c>A: continue
            margins.append(f(I(a+c,min(b+d,Q(A)))).abslo())
    floor=min(margins)
    assert floor>=I(eta).b, 'sum of two potential root intervals not excluded'
    assert GMIN/4>eta
    return merged,count,floor

def main():
    boxes,count,floor=certify()
    eta=Q(1,10**6); b=eta**2; lam=Q(88394823289,50000000000)
    U=Q(2872593316,10**10)
    # Bounded-group reallocation, not substitution of group size for own k.
    # The proof pays high groups and external edges on the same population.
    assert PI.b*PI.b<10*S*S
    e=2*lam*b; v=3*lam/2-1; mu=3*lam/2
    assert 0<e<v and e<2*mu
    for r in range(2,100):
        H=r*(1+lam*(r-2)/2)
        assert H-2*(r-1)==(r-2)*(lam*r/2-1)
        assert H-2*(r-1)>=v*(r-2)
        assert H-r>=mu*(r-2)
    # Thus 2 C + 2 lambda b (C-1/8)_+ <= U.
    bound=(U+lam*b/Q(4))/(2+2*lam*b)
    gain=U/2-bound
    assert gain>0 and bound<Q(1436296658,10**10)
    assert (2+2*lam*b)*bound==U+lam*b/4
    # Every hypothetical double-site density d>0 can use A>2/d,
    # but a positive slack alone does not contradict a nonzero budget.
    d=Q(1,8); payment=4*b*max(d-Q(1,8),0)
    assert 2*d+lam*payment/2<U
    # Changed control: payment in the dual is lambda/2, not lambda.
    wrong=(U+lam*b/2)/(2+4*lam*b)
    rejected=False
    try: assert (2+2*lam*b)*wrong==U+lam*b/4
    except AssertionError: rejected=True
    assert rejected
    print(json.dumps({'kernel':'Xu v3 Section 6.6 Legendre-12',
        'A':16,'eta':str(eta),'b':str(b),'interval_nodes':count,
        'potential_root_boxes':[[str(a),str(c)] for a,c in boxes],
        'sum_margin_lower':str(Q(floor,S)),
        'merger_bound':str(bound),'gain_over_U_over_2':str(gain),
        'merger_bound_decimal':format(float(bound),'.17g'),
        'gain_decimal':format(float(gain),'.8e'),
        'double_density_control':'1/8 remains feasible in this augmented inequality',
        'changed_control':'wrong dual factor rejected'},indent=2))
if __name__=='__main__': main()
