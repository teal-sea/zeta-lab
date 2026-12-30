#!/usr/bin/env python3
"""Exact spline moments and adversarial-mask diagnostics, stdlib only."""
from fractions import Fraction as Q
from math import comb, pi, sqrt
import json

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

def integ(a,l,r): return sum((x*(r**(i+1)-l**(i+1))/Q(i+1) for i,x in enumerate(a)),Q(0))
def val(a,x): return sum((v*x**i for i,v in enumerate(a)),Q(0))
def shiftpow(s,n): return [Q(comb(n,j))*s**(n-j) for j in range(n+1)]
def moments(h,t):
 pieces=[]
 for b in range(3):
  w=[Q(0)]
  for k in range(b+4):
   s=(3-k)*h
   z=add([x/Q(6) for x in shiftpow(s,3)],[t*s,t])
   w=add(w,[(-1)**(k+1)*comb(6,k)*x/h**6 for x in z])
  pieces.append((b*h,(b+1)*h,w))
 m=val(pieces[0][2],0)
 j=sum((integ([Q(0)]+w,l,r) for l,r,w in pieces),Q(0))
 q=sum((integ([Q(0)]+mul(w,w),l,r) for l,r,w in pieces),Q(0))
 mu=m+2*j; variance=2*q-4*j*j
 assert val(pieces[-1][2],3*h)==0
 for a,b in zip(pieces,pieces[1:]): assert val(a[2],a[1])==val(b[2],b[0])
 return mu,variance,j

def certificate(h,t,p):
 assert 0<h<Q(1,6) and t>0 and 0<p<=1
 mu,v,j=moments(h,t)
 assert v>=0
 margin=p*mu*mu-(1-p)*v
 A=1/(2*pi*sqrt(float(t)))
 floor=4*float(t)*(float(p*mu)-sqrt(float(p*(1-p)*v)))
 return {'h':str(h),'t':str(t),'p':str(p),'mu':str(mu),'variance':str(v),'margin':str(margin),'positive':mu>0 and margin>0,'A_display':A,'naive_2_over_p':float(2/p),'outside_incidence_floor_display':floor}

def main():
 # Fixed rational witness, not a floating-point optimized certificate.
 h=Q(4,25)
 rows=[]
 for p in [Q(1,4),Q(2731472,10**7)]:
  feasible=[]
  for n in range(1,101):
   t=Q(n,10000)
   z=certificate(h,t,p)
   if z['positive']: feasible.append(z)
  assert feasible
  rows.append(min(feasible,key=lambda z:z['A_display']))
 # All-density scaling identity at fixed c=t/h^2.
 c=Q(1,20)
 mu1,v1,j1=moments(Q(1),c)
 # mu=m0/h^3+2*j0/h, V=q0/h^4-4*j0^2/h^2.
 m0=mu1-2*j1; q0=v1+4*j1*j1
 assert m0>0
 for h0 in [Q(1,10),Q(1,20),Q(1,100)]:
  mu,v,j=moments(h0,c*h0*h0)
  assert mu==m0/h0**3+2*j1/h0
  assert v==q0/h0**4-4*j1*j1/h0**2
 # Verified readable floors and a radius bound use rational comparisons only.
 for row,lower in zip(rows,[Q(63,10000),Q(15,1000)],strict=True):
  p=Q(row['p']); t=Q(row['t']); mu=Q(row['mu']); v=Q(row['variance'])
  gap=p*mu-lower/(4*t)
  assert gap>0 and gap*gap>p*(1-p)*v
  assert 4*Q(314,100)**2*t*Q(27,10)**2>1 # pi>3.14 implies A<2.7
  row['verified_incidence_floor']=str(lower)
 # All-density sufficient bound: h<=1/10 and h^2<=p/4.
 assert Q(69,100)**2>Q(591,1400)/4
 # Macroscopic segregation is a geometric control, not an arithmetic model.
 # Double sites at 2*n and single sites beyond the double block.
 doubles=[2*n for n in range(100)]
 singles=[205+n for n in range(600)]
 A=Q(27,10)
 assert all(abs(x-y)>A for x in doubles for y in singles)
 assert any(0<abs(x-y)<A for x in doubles for y in doubles)
 # Adversarial scalar two-atom law saturates mask Cauchy, no independence.
 p=Q(1,4); a=Q(3); b=Q(1); mean=p*a+(1-p)*b
 var=p*(a-mean)**2+(1-p)*(b-mean)**2
 assert (p*a-p*mean)**2==p*(1-p)*var
 # Changed control: increased quartic penalty loses positive-mask certificate.
 changed=certificate(Q(4,25),Q(1,100),p)
 assert not changed['positive']
 rejected=0
 try:
  assert p*a>=p*mean
 except AssertionError: pass
 else:
  # Use a low-value mask, which is the adverse direction.
  try: assert p*b>=p*mean
  except AssertionError: rejected+=1
 assert rejected==1
 print(json.dumps({'witnesses':rows,'scaling':{'m0':str(m0),'j0':str(j1),'q0':str(q0)},'changed_control':changed,'lesions_rejected':rejected,'segregated_control':'outside dyad need not mean singleton'},indent=2))
if __name__=='__main__': main()
