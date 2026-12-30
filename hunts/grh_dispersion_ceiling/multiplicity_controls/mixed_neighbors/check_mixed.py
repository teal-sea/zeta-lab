#!/usr/bin/env python3
"""Bounded stdlib interval certificate and exact all-integer dual.
Only the sibling's directed interval primitives are reused, not its main.
"""
from fractions import Fraction as Q
from pathlib import Path
import importlib.util, json, math, sys
sys.dont_write_bytecode=True
spec=importlib.util.spec_from_file_location('interval_primitives',Path(__file__).resolve().parents[1]/'neighbor_slack/check_slack.py')
z=importlib.util.module_from_spec(spec); spec.loader.exec_module(z)
I,S,PI,trig=z.I,z.S,z.PI,z.trig
H=z.C
G=[Q(1),Q(-95913,10**6),Q(16977,10**6),Q(-1307,10**6),Q(244,10**6)]
lam=Q(88394823289,50000000000); t=Q(9,5)
alpha=Q(161000000000,172605176711); beta=Q(11605176711,172605176711)
U=Q('0.2872593316')
V=Q(600015427276530300650354041638695299955093085852828313,1998794272402867412061388800000000000000000000000000000)
# Recorded coefficients and widths, not a reconstruction of Xu's constants.
A=Q(8); d=2/A; floor=Q(1,500000000)
wa=alpha*lam/2; wb=beta*t

def transform(x,C):
    zz=PI*x; sn,cs=trig(zz)
    j=[sn/zz,sn/(zz*zz)-cs/zz]
    for l in range(1,2*len(C)-2): j.append((2*l+1)*j[-1]/zz-j[-2])
    v=sum((c*(-1)**m*j[2*m] for m,c in enumerate(C)),I(0))
    dv=-j[1]
    for m in range(1,len(C)):
        l=2*m
        dv=dv+C[m]*(-1)**m*(j[l-1]-(l+1)*j[l]/zz)
    return v,PI*dv

def enclosure(a,b,C):
    m=(a+b)/2; r=(b-a)/2
    v,dv=transform(I(m),C)
    # |f''| <= pi^2/3 sum |C| < 6 on the whole real axis.
    assert Q(10,3)*sum(map(abs,C))<6 and PI.b**2<10*S*S
    return v+dv*I(-r,r)+I(-3*r*r,3*r*r)

def certify():
    # On [0,1/2], cos(2 pi x u)>=0. Both profiles >=1/2,
    # and int cos(2 pi x u)du >=2/pi>1/2, so both f>=1/4.
    assert min(1-sum(map(abs,C[1:])) for C in (H,G))>Q(1,2)
    assert (wa+wb)/16>floor
    todo=[(Q(1,2),A,0)]; accepted=[]; nodes=0; root_boxes=[]
    while todo:
        a,b,depth=todo.pop(); nodes+=1
        h=enclosure(a,b,H); g=enclosure(a,b,G)
        lower=wa*Q(h.abslo(),S)**2+wb*Q(g.abslo(),S)**2
        if lower>=floor:
            accepted.append((a,b,lower))
            if h.abslo()==0: root_boxes.append((a,b,Q(g.abslo(),S)))
            continue
        assert depth<28 and nodes<25000, 'bounded interval search exhausted'
        m=(a+b)/2
        todo.extend([(a,m,depth+1),(m,b,depth+1)])
    accepted.sort()
    assert accepted[0][0]==Q(1,2) and accepted[-1][1]==A
    assert all(accepted[i][1]==accepted[i+1][0] for i in range(len(accepted)-1))
    return nodes,accepted,root_boxes

def main():
    nodes,boxes,roots=certify()
    h2=1+lam/2; c2=(1+t/2)**2
    R=alpha*U+beta*V
    q=1-2/c2; r=2*V/c2
    crossing=(R+floor*d-r)/(q+floor)
    improved=(q*R+floor*r+q*floor*d)/(q+floor)
    assert d<crossing<1 and r+q*d<improved<R
    # New dual for aggregate cost plus the independently retained square budget.
    u=q/(q+floor); v=floor/(q+floor)
    ap=u*alpha; bp=u*beta+v*2/c2
    assert ap+bp+u*floor==1
    assert ap*h2+bp*c2==2
    assert improved==ap*U+bp*V+u*floor*d
    assert crossing+c2*(improved-crossing)/2==V
    # Infinite tail: original gap and square-only gap, each nonnegative.
    # c(k)-c2*k/2=(k-2)*(t^2*k/4-(1-t/2)^2/2).
    assert t*t/2-(1-t/2)**2/2>0
    for k in range(1,101):
        h=1+lam*(k-1)/2; c=(1+t*(k-1)/2)**2
        assert alpha*h+beta*c-k==beta*t*t*(k-1)*(k-2)/4
        if k>=2:
            assert c-c2*k/2==(k-2)*(t*t*k/4-(1-t/2)**2/2)>=0
            assert ap*h+bp*c-k>=0
    # SAME t comparator using the supplied unrounded decimal bracket.
    Ulo=Q('0.28725933158112038'); Uhi=Q('0.28725933158112039')
    old_lo=alpha*Ulo+beta*V; old_hi=alpha*Uhi+beta*V
    assert improved<old_lo
    # A finite extremizer for the aggregate-plus-square relaxation.
    x1=crossing; x2=(improved-crossing)/2
    assert min(x1,x2)>0 and x1+x2<1
    assert x1+2*x2+floor*(x1-d)==R
    assert x1+c2*x2==V
    # Deliberately changed controls must fail at the intended assertion.
    rejects=0
    for wrong in (ap*U+bp*V-u*floor*d, ap*U+bp*V+2*u*floor*d):
        try: assert wrong==improved
        except AssertionError: rejects+=1
    try: assert (wa*0+wb*0)>=floor
    except AssertionError: rejects+=1
    # Density Cauchy polynomial on unequal own counts, with exact arithmetic.
    masses=[Q(1,20),Q(1,40),Q(1,100)]; ks=[1,2,5]
    pop=sum(masses); jj=sum(x*k for x,k in zip(masses,ks))
    second=sum(x*k*k for x,k in zip(masses,ks))
    cost=sum(x*(1+t*(k-1)/2)**2 for x,k in zip(masses,ks))
    assert jj*jj<=pop*second
    assert pop*cost>=((1-t/2)*pop+t*jj/2)**2
    assert sum(Q(0)*k for k in ks)==0  # separate B=0 branch
    assert sum(masses)==sum(x*(1+Q(0)*(k-1)/2)**2 for x,k in zip(masses,ks))
    assert rejects==3
    out={'A':str(A),'mixed_floor':str(floor),'weights':[str(wa),str(wb)],
         'interval_nodes':nodes,'accepted_intervals':len(boxes),
         'minimum_verified_leaf_lower':str(min(c for a,b,c in boxes)),
         'H_small_value_boxes':[[str(a),str(b),str(c)] for a,b,c in sorted(roots)],
         'R_rounded_input':str(R),'improved_bound':str(improved),
         'improved_decimal':format(float(improved),'.17g'),
         'gain_over_rounded_exact':str(R-improved),
         'unrounded_comparator_bracket':[str(old_lo),str(old_hi)],
         'gain_over_unrounded_lower':str(old_lo-improved),
         'gain_over_unrounded_lower_decimal':format(float(old_lo-improved),'.12g'),
         'new_dual':[str(ap),str(bp)],'crossing_x1':str(crossing),
         'changed_controls_rejected':rejects,
         'infinite_tail':'two displayed polynomial factorizations; not finite enumeration',
         'status':'conditional analytic derivation; exact interval and rational checks'}
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__': main()
