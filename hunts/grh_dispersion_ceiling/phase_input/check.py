"""Rational controls for a conditional implication, not a zeta computation."""
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit('enable assertions')


def integ(f, shift=0):
    return sum(Q(x, 1+j+shift) for j, x in enumerate(f))


def V(f, g):
    return (f[0]*g[0]+sum(Q(i*j*x*y, i+j-1) for i,x in enumerate(f)
                           for j,y in enumerate(g) if i*j))/12


def data(f):
    assert sum(f) == 0
    A = f[0]/2+integ(f)
    # Integrate D1 term by term. Integral of the tail integral = int u f(u) du.
    raw = f[0]*(Q(1,2)-Q(1,2)-Q(1,6))+integ(f)/2-integ(f)/2-integ(f,1)
    return A,V(f,f),raw+A/2


base = tuple(map(Q,(6,0,-6,0)))
extra = tuple(map(Q,(1,0,-3,2)))
B = Q(11,60)
assert data(base) == (7,7,1) and data(extra) == (1,B,B) and V(base,extra)==1
assert 2*data(base)[2]**2/data(base)[1] == Q(2,7)
print('A,V,K:',data(base),data(extra),'cross V = 1; critical cap 2/7')
for cap,mu,expected in [(Q(1,4),Q(9,10),Q(10089,11519)),
                         (Q(1,5),Q(4,5),Q(256,291)),
                         (Q(1,6),Q(3,4),Q(579,655))]:
    assert 0<mu<1 and 0<cap<Q(2,7)
    D = Q(1,4)+mu*cap/(2*(1-mu))
    assert D>B
    b = 1/(D-B)
    A,v,K = data([x+b*y for x,y in zip(base,extra)])
    assert (A,v,K) == (7+b,7+2*b+B*b*b,1+B*b)
    assert v-K*K/D == A > 0
    p = mu*A*A/(v-K*K/D+mu*A*A)
    assert Q(7,8)<p==expected<1
    assert (v-mu*(1/p-1)*A*A)*D == K*K
    assert (v-mu*Q(1,7)*A*A)*D < K*K
    print('cap',cap,'mu',mu,'b',b,'p >=',p,'gain',p-Q(7,8))

# Joint two-taper controls. Old case: F0=8S, F1=F0/7+iU.
p = Q(7,8)
v0 = 64*p*(1-p)
r = B-v0/49
u = Q(1,4)-v0/49-r
assert v0==7 and 8*p==7 and v0/7==1 and r>0 and u>0
assert v0/49+r==B and Q(1,4)+v0/49-r-u == Q(2,7)
# p=1: covariance V-4 K K^t for the independent real noises.
x,y,z = 7-4,1-4*B,B-4*B*B
assert x>0 and x*z-y*y>0
print('reduced data have a 7/8 law at 2/7, and all-simple laws at all three caps')
# CUE reference, exact double sums. Half support has no excess triangle.
for n in (1,2,7,20,50,100):
    for h in (Q(1,2),Q(3,4),Q(99,100),Q(1)):
        m = int(h*n)
        num = sum(max(j+k-n,0) for j in range(1,m+1) for k in range(1,m+1))
        width = max(2*m-n,0)
        assert 6*num == width*(width+1)*(width+2)
        if h<=Q(1,2): assert num==0
    print('CUE full sum / N^3',n,Q(num,n**3))
print('Conditional algebra only. Both long detector input and zeta phase cap unproved.')
