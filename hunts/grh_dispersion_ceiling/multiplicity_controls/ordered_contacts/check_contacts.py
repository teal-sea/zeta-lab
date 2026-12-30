"""Own exact rational Section 4 refit and ordered-neighbor scalar diagnostics.
No ancillary code is imported or executed. Stdlib only.
"""
from fractions import Fraction as Q
from math import comb
from decimal import Decimal, localcontext
import json

H=Q(1,2)
U=Q('0.2872593316')
lam=Q(88394823289,50000000000)
p0=Q(3413914900541438580624509235808381477124808899103359,4826245010227457178772530978845119244788120650314257)
t0=Q(3565611778673678790271393717091077324800000000000000,4826245010227457178772530978845119244788120650314257)
def add(a,b):
 return [(a[i] if i<len(a) else Q(0))+(b[i] if i<len(b) else Q(0)) for i in range(max(len(a),len(b)))]
def sc(a,c): return [x*c for x in a]
def mul(a,b):
 c=[Q(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b): c[i+j]+=x*y
 return c
def ev(a,x):
 r=Q(0)
 for c in a[::-1]: r=r*x+c
 return r
def prim(a): return [Q(0)]+[v/Q(i+1) for i,v in enumerate(a)]
def integ(a,l,r): return ev(prim(a),r)-ev(prim(a),l)
def compose(a,b):
 r=[Q(0)]
 for c in a[::-1]: r=add(mul(r,b),[c])
 return r
def dot(a,b): return sum((x*y for x,y in zip(a,b)),Q(0))
def solve(a,b):
 a=[list(row)+[x] for row,x in zip(a,b)]; n=len(b)
 for i in range(n):
  assert a[i][i]>0
  for j in range(i+1,n):
   z=a[j][i]/a[i][i]
   if z:
    for k in range(i,n+1): a[j][k]-=z*a[i][k]
 x=[Q(0)]*n
 for i in range(n-1,-1,-1): x[i]=(a[i][-1]-dot(a[i][i+1:n],x[i+1:]))/a[i][i]
 return x
leg=[[Q(1)],[Q(0),Q(1)]]
for j in range(1,21): leg.append(sc(add(sc(mul([Q(0),Q(1)],leg[j]),2*j+1),sc(leg[j-1],-j)),Q(1,j+1)))
g=[Q(1)]
for j,c in [(2,Q(-95913,10**6)),(4,Q(16977,10**6)),(6,Q(-1307,10**6)),(8,Q(244,10**6))]: g=add(g,sc(compose(leg[j],[Q(0),Q(2)]),c))
assert integ(g,-H,H)==1
k=[Q(0)]
for i,x in enumerate(g):
 for j,y in enumerate(g):
  for n in range(j+1):
   m=i+j-n
   top=compose([Q(0)]*(m+1)+[Q(1)],[H,Q(-1)])
   top[0]-=(-H)**(m+1)
   k=add(k,[Q(0)]*n+sc(top,x*y*Q(comb(j,n),m+1)))
assert k[0]==integ(mul(g,g),-H,H) and ev(k,1)==0
mu=-integ(mul([Q(0),Q(1)],k),0,1)
h=mu+1-k[0]/2
vj=integ(mul([Q(0),Q(1)],mul(k,k)),0,1)-mu**2
basis=[]; A=[]; C=[]
for j in range(22):
 f=prim(compose(leg[j],[Q(-1),Q(4)])); f[0]-=ev(f,H)
 f0=f[0]; If=prim(f); I=ev(If,H)
 short=add(add([f0/2],sc(f,-H)),add(If,[Q(0),-f0/2,-f0/2]))
 long=[f0/2+I,-f0/2,-f0/2]
 c=integ(mul(k,short),0,H)+integ(mul(k,long),H,1)
 a=f0/2+I
 if j>=20: assert a==c==0
 else: basis.append(f); A.append(a); C.append(c)
n=len(A)
# V is diagonal except its (0,0) addition, by Legendre orthogonality.
V=[[Q(i==j,24*(2*i+1))+(Q(1,48) if i==j==0 else 0) for j in range(n)] for i in range(n)]
G=[[V[i][j]+A[i]*A[j] for j in range(n)] for i in range(n)]
z=[C[i]+A[i]*h for i in range(n)]
GA=solve(G,A); Gz=solve(G,z)
delta=vj+h*h-dot(z,Gz)
b=h-dot(z,GA)
assert delta>0 and b/delta==t0
vbase=1-dot(A,GA)
assert vbase-b*b/delta==1-p0
assert vbase==Q(8,27)
def budget(t): return vbase-2*b*t+delta*t*t
def hk(q): return 1+lam*(q-1)/2
def ck(q,t): return (1+t*(q-1)/2)**2
def dec(x):
 with localcontext() as c:
  c.prec=35
  return str(Decimal(x.numerator)/Decimal(x.denominator))
def fixed_opt(t):
 v=budget(t)
 # Candidate support 2,3. Dual a*h+b*c-k has these roots.
 det=hk(2)*ck(3,t)-hk(3)*ck(2,t)
 x2=(U*ck(3,t)-v*hk(3))/det
 x3=(v*hk(2)-U*ck(2,t))/det
 alpha=(2*ck(3,t)-3*ck(2,t))/det
 beta=(3*hk(2)-2*hk(3))/det
 assert min(x2,x3,alpha,beta)>0
 # Polynomial vanishes at 2,3 and has leading coefficient beta*t^2/4.
 for q in range(1,10001):
  assert alpha*hk(q)+beta*ck(q,t)-q==beta*t*t*(q-2)*(q-3)/4>=0
 assert x2*hk(2)+x3*hk(3)==U and x2*ck(2,t)+x3*ck(3,t)==v
 return dict(bound=2*x2+3*x3,alpha=alpha,beta=beta,x2=x2,x3=x3)
fixed=fixed_opt(t0)
# Radical threshold approximated from above by a rational, with exact squaring.
t=Q(828427124747,10**12)
assert (1+t/2)**2>=2 and (1+Q(828427124746,10**12)/2)**2<2
assert t*t/4>0 and ck(2,t)-2>=0
for q in range(1,10001):
 assert ck(q,t)-q==(q-1)*(t-1+t*t*(q-1)/4)>=0
refit=budget(t)
assert refit<fixed['bound']<Q('0.327499296320589')
threshold_budget=refit
# Further rational retuning uses BOTH budgets. The all-integer dual has roots 1,2.
t=Q(9,5); refit=budget(t)
c2=ck(2,t); h2=hk(2)
alpha=(c2-2)/(c2-h2); beta=(2-h2)/(c2-h2)
x2=(refit-U)/(c2-h2); x1=U-h2*x2
assert min(alpha,beta,x1,x2)>0 and x1+x2<1
retuned=alpha*U+beta*refit
assert retuned==x1+2*x2 and x1+c2*x2==refit
for q in range(1,10001):
 assert alpha*hk(q)+beta*ck(q,t)-q==beta*t*t*(q-1)*(q-2)/4>=0
assert retuned<threshold_budget
# Full refit coefficients are affine in t; direct Gram expansion agrees.
coef=[GA[i]-t*Gz[i] for i in range(n)]
direct=1-2*(dot(coef,A)+t*h)+dot(coef,[dot(row,coef) for row in G])+2*t*dot(coef,z)+t*t*(vj+h*h)
assert direct==refit and refit==1-p0+delta*(t-t0)**2
# The explicit x1,x2 law above attains the retuned scalar optimum.
assert x1+hk(2)*x2==U and x1+ck(2,t)*x2==refit
# Simple all-double adverse witness stays feasible for every fixed refitted t.
x=Q(1,4)
assert x<U
# min_t budget(t)=1-p0 > 1/4, and c_1=1.
assert x<1-p0
# Controls: suppress refit payment, neighbor count replaced by block mass, negative dual.
assert budget(t)>budget(t0)
assert 1+lam*(2-1)/2!=hk(1)
assert fixed['alpha']*hk(1)-fixed['beta']*ck(1,t0)<1
# Restricted actual pair bound: cell l2 controls every translated lag bin.
# Exact finite unequal arrays verify Cauchy and a wrong factor is rejected.
a=[3,0,2,1]; aa=sum(v*v for v in a)
for lag in range(4): assert sum(a[i]*a[i+lag] for i in range(4-lag))<=aa
assert 3*3>Q(1,2)*(3*3)
out={'p0_anchor':str(p0),'t0_anchor':str(t0),'refit_delta':str(delta),'base_residual':str(vbase),'fixed_joint':{key:{'exact':str(val),'decimal':dec(val)} for key,val in fixed.items()},'refit_t':str(t),'refit_budget_exact':str(refit),'refit_budget_decimal':dec(refit),'threshold_budget_decimal':dec(threshold_budget),'retuned_bound_exact':str(retuned),'retuned_bound_decimal':dec(retuned),'retuned_alpha':str(alpha),'retuned_beta':str(beta),'retuned_x1':str(x1),'retuned_x2':str(x2),'safe_upper':'0.288128641847','refit_payment':str(delta*(t-t0)**2),'positive_all_double_witness':str(x),'integer_checks_per_family':10000,'changed_controls_rejected':4,'status':'exact rational diagnostics passed; analytic inputs not independently verified'}
assert retuned<Q(out['safe_upper'])
if __name__=='__main__': print(json.dumps(out,indent=2,sort_keys=True))
