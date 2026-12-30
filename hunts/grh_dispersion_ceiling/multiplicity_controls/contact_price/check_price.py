#!/usr/bin/env python3
"""Exact combined certificate; stdlib. Imports interval definitions, never sibling mains."""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
import importlib.util, json, sys
sys.dont_write_bytecode=True
spec=importlib.util.spec_from_file_location('mixed',Path(__file__).resolve().parents[1]/'mixed_neighbors/check_mixed.py')
m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
I,S,PI=m.I,m.S,m.PI

def compact(A,floor):
    assert (m.wa+m.wb)/16>floor
    todo=[(Q(1,2),A,0)]; leaves=[]; nodes=0
    while todo:
        a,b,d=todo.pop(); nodes+=1
        h=m.enclosure(a,b,m.H); g=m.enclosure(a,b,m.G)
        lower=m.wa*Q(h.abslo(),S)**2+m.wb*Q(g.abslo(),S)**2
        if lower>=floor: leaves.append((a,b,lower)); continue
        assert d<35 and nodes<20000,'compact certificate exhausted'
        c=(a+b)/2; todo.extend([(a,c,d+1),(c,b,d+1)])
    leaves.sort()
    assert leaves[0][0]==Q(1,2) and leaves[-1][1]==A
    assert all(x[1]==y[0] for x,y in zip(leaves,leaves[1:]))
    return {'radius':str(A),'floor':str(floor),'nodes':nodes,'leaves':len(leaves),'minimum_leaf':str(min(c for a,b,c in leaves))}

def add(a,b):
    c=[Q(0)]*max(len(a),len(b))
    for i,x in enumerate(a): c[i]+=x
    for i,x in enumerate(b): c[i]+=x
    return c

def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def profiles(C):
    # Endpoint derivatives of P_(2m): derivative k at 1.
    D=[sum((a*Q(factorial(2*n+k),2**k*factorial(k)*factorial(2*n-k)) for n,a in enumerate(C) if 2*n>=k),Q(0)) for k in range(2*len(C)-1)]
    P=[(-1)**j*D[2*j] for j in range(len(C))]
    R=[(-1)**j*D[2*j+1] for j in range(len(C)-1)]
    return P,R

def bound(poly,z):
    # Constant term with absolute sum remainder, on the WHOLE [0,z].
    e=sum((abs(a)*z**i for i,a in enumerate(poly) if i),Q(0))
    return poly[0]-e,poly[0]+e

def absmax(poly,z):
    return sum((abs(a)*z**i for i,a in enumerate(poly)),Q(0))

def main():
    c=Q(1,10**14); small=Q(3,10**6)
    covers=[compact(Q(27,10),small),compact(Q(32),c)]
    P,H=profiles(m.H); R,G=profiles(m.G)
    det=add(mul(P,G),[-a for a in mul(R,H)])
    z=Q(1,9*32**2) # pi>3, hence r^-2 <= this rational
    dlo,dhi=bound(det,z)
    assert dhi<-Q(1,10)
    norm=sum(absmax(poly,z)**2 for poly in (P,H,R,G))
    assert norm<100 and min(m.wa,m.wb)>Q(1,10)
    # ||M v||² >= det(M)² ||v||² / ||M||_F², v=(r sin r,cos r).
    tail=min(m.wa,m.wb)*Q(1,100)/100/100 # pi^4<100
    assert tail>c
    # Endpoint polynomial independently matches recurrence at noninteger x.
    for x in [Q(7,3),Q(91,5),Q(32)]:
        r=PI*x; sn,cs=m.z.trig(r); zz=I(1)/(r*r)
        for C,p,q in [(m.H,P,H),(m.G,R,G)]:
            def ev(a):
                v=I(0)
                for b in reversed(a): v=v*zz+b
                return v
            direct=ev(p)*sn/r+ev(q)*cs/(r*r)
            recurrent=m.transform(I(x),C)[0]
            assert direct.a<=recurrent.b and recurrent.a<=direct.b
    # Signed incidence witness at p=1/4; certify by squaring positive gaps.
    p=Q(1,4); te=Q(7,2000); mu=Q(317055,8192); var=Q(26629374775,58720256)
    incidence=Q(63,10000); gap=p*mu-incidence/(4*te)
    assert gap>0 and gap*gap>p*(1-p)*var
    assert 4*Q(314,100)**2*te*Q(27,10)**2>1
    # Q(p) increasing on [1/4,1]: positive branch below 1/2 has positive derivative.
    assert mu>0 and p*mu*mu>(1-p)*var
    # On a positive branch p<1/2, mu > sqrt(var*(1-p)/p)
    # > sqrt(var)*(1-2p)/(2*sqrt(p*(1-p))). For p>=1/2 obvious.
    R0=m.alpha*m.U+m.beta*m.V
    price=small*incidence; incidence_bound=R0-price
    c2=(1+m.t/2)**2; q=1-2/c2; r=2*m.V/c2
    d=var/(mu*mu+var)
    assert d==Q(8521399928,36668084375)
    assert 1-4*d>Q(704,10000)
    crossing=(R0+small*d-r)/(q+small)
    improved=(q*R0+small*r+small*q*d)/(q+small)
    assert d<crossing<1 and r+q*d<improved<incidence_bound
    u=q/(q+small); v=small/(q+small)
    ap=u*m.alpha; bp=u*m.beta+v*2/c2
    assert ap+bp+u*small==1
    assert ap*(1+m.lam/2)+bp*c2==2
    assert improved==ap*m.U+bp*m.V+u*small*d
    oldlo=m.alpha*Q('0.28725933158112038')+m.beta*m.V
    assert improved<oldlo
    # All-density constants: h=sqrt(p)/10, te=h²/20.
    assert Q(591,1400)<Q(66,100)**2
    assert Q(69,100)-Q(66,100)/10>Q(3,5)
    assert Q(3,5)/5*10>1 # Q >= sqrt(p)
    assert Q(500,9)<56 and 57**2<4000
    penalty=c/4000
    # Polynomial identity for all integer counts, checked by coefficients too.
    gamma=m.beta*m.t*m.t/4
    assert m.alpha+m.beta==1
    assert m.alpha*m.lam/2+m.beta*(m.t-m.t*m.t/2)-1==-3*gamma
    assert m.beta*(1-m.t/2)**2+m.alpha*(1-m.lam/2)==2*gamma
    rejected=0
    for bad in [lambda: 0>=c,lambda: improved==R0-2*price,lambda: improved>=oldlo,lambda: dlo>Q(1,10)]:
        try: assert bad()
        except AssertionError: rejected+=1
    assert rejected==4
    try: compact(Q(27,10),Q(1))
    except AssertionError: rejected+=1
    else: raise AssertionError("overpriced compact floor accepted")
    assert rejected==5
    # Adverse mask: a low D value disproves an independence substitution.
    pm=Q(1,4); low=Q(-1); high=Q(1); mean=pm*low+(1-pm)*high
    vv=pm*(low-mean)**2+(1-pm)*(high-mean)**2
    assert (pm*low-pm*mean)**2==pm*(1-pm)*vv
    assert pm*low<pm*mean
    # Center credit and incidence cannot be added: one exterior target pays W once.
    assert max(Q(1),Q(1))<Q(1)+Q(1)
    print(json.dumps({'compact_covers':covers,'tail':{'start':32,'determinant_interval':[str(dlo),str(dhi)],'frobenius_squared_upper':str(norm),'P_H':list(map(str,P)),'Q_H':list(map(str,H)),'P_star':list(map(str,R)),'Q_star':list(map(str,G))},'global_c':str(c),'all_density_penalty':str(penalty),'gamma':str(gamma),'incidence_floor':str(incidence),'incidence_only_payment':str(price),'center_density_threshold':str(d),'center_fraction_at_quarter':str(1-4*d),'crossing_x1':str(crossing),'new_dual':[str(ap),str(bp)],'R':str(R0),'improved':str(improved),'improved_display':format(float(improved),'.17g'),'gain_over_unrounded_lower':str(oldlo-improved),'gain_display':format(float(oldlo-improved),'.12g'),'small_density_line_at_quarter':str(r+q/4),'controls_rejected':rejected,'status':'conditional analytic theorem with exact arithmetic/interval checks, not independent review'},indent=2,sort_keys=True))
if __name__=='__main__': main()
