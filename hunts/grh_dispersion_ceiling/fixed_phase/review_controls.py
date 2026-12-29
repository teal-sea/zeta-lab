"""Finite arithmetic and counterchecks for the review. Not a proof of an asymptotic."""
from fractions import Fraction as Q
from itertools import product
from math import comb, log, pi, exp, fsum
import cmath
if not __debug__:
    raise SystemExit('enable assertions')
h,b,eta=Q(9,10),Q(43,50),Q(1,100)
s=h*h/2; main=(2*h-1)**3/6
assert main==Q(32,375) and (s-main)/2==Q(959,6000)
assert Q(1,8)-main==Q(119,3000)
assert 2*h-2+3*eta==-Q(17,100)
# Integrate the affine kernel on the deleted square by its corner mean.
band=(h*h-b*b)/2
ref=(h-b)**2*sum(x+y-1 for x,y in product((b,h),repeat=2))/4
assert band==Q(22,625) and ref==Q(19,15625)
assert main-ref==Q(3943,46875) and Q(1,8)-band==Q(449,5000)
allowed=Q(1,8)-band-(main-ref)
assert allowed==Q(2131,375000)>0
assert h+b-1+eta==Q(77,100) and (h-b)**2/((2*h-1)**2/2)==Q(1,200)
assert (h*h-Q(17,20)**2)/2-(h-Q(17,20))**2*(h+Q(17,20)-1)>Q(119,3000)
# Local factors: z=p^{-s}; the derivative vanishes at z=1. Check more than the degree.
for p in (3,5,7,11,101):
    for z in (Q(0),Q(1),Q(2,3),Q(1,p)):
        raw=(1-Q(1,(p-1)**2))*(1+z/(p-2))*(1-z/p)
        assert raw==1-(1-z)**2/(p-1)**2
    assert 1-(1-Q(1,p))**2/(p-1)**2==1-Q(1,p**2)
for z in (Q(0),Q(1,2),Q(1),Q(3,2)):
    assert 2*z*(1-z/2)==1-(1-z)**2
for odd in (101,10001,1000001):
    assert abs(-1+log(odd/(odd-1))/2)>.98
print('Reference, removed square, residual budget, odd jumps, Euler factors: PASS')
# Test mu/log cancellations by replacing logs of distinct primes by integer labels.
for m in range(2,350):
    ps=[j for j in range(2,m+1) if m%j==0 and all(j%k for k in range(2,j))]
    for j in range(4):
        left=sum((-1)**sum(t)*sum(p*v for p,v in zip(ps,t))**j for t in product((0,1),repeat=len(ps)))
        deriv=[1]+[0]*j
        for p in ps:
            deriv=[-sum(comb(i,r)*p**r*deriv[i-r] for r in range(1,i+1)) for i in range(j+1)]
        assert left==deriv[j]
        if len(ps)>j: assert left==0
print('Divisor cancellation, including nonsquarefree inputs: PASS')
# Finite complex Poisson sign control. Smooth W; no asymptotic assertion.
e=lambda x:cmath.exp(2j*pi*x)
def W(u):return exp(4-1/((u-1)*(2-u))) if 1<u<2 else 0.
n,a,X=7,13,16; y=n*X/a
orig=sum(log(k)*e(-a*k/n)*W(k/y) for k in range(1,int(2*y)+1))
def fourier(r):
    return y*sum(log(y*t)*W(t)*e(r*X*t/a) for t in (1+(l+.5)/2048 for l in range(2048)))/2048
poiss=sum(fourier(j*n-a) for j in range(-27,32))
assert abs(orig-poiss)<1e-8 and abs(orig-poiss.conjugate())>.01
print('Poisson orientation passes, reversed phase fails')
