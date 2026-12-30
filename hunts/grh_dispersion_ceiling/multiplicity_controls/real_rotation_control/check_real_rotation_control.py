"""Independent checks of the on-circle example, not of the zeta function."""
from sympy import I, Rational as R, Poly, simplify, symbols, expand, sqrt, cos, pi
from itertools import product
assert __debug__
x,X,z=symbols('x X z',real=True)
s6,s10,s15=map(sqrt,(6,10,15))
x0=s6-s15
c=(5*s15-2*s6)/18
Q=3*X**2+(4*s6-s15)*X-12*(1+s10)
H=972*((2*x**2+c*x-R(1,2))**2-(1-c*c)*(1-x*x)).subs(x,X/6)
assert expand(H-(X-x0)**2*Q)==0
assert 0<c<1 and -6<x0<0
assert Q.subs(X,-6)>0 and Q.subs(X,0)<0 and Q.subs(X,6)>0
assert simplify(Q.subs(X,x0))==45*(2-s10)<0
assert simplify(c-(2*(x0/6)**3-7*x0/12))==0
assert simplify(R(7,2)-6*(x0/6)**2)==s10
P=Poly(z**4+z**3+z**2+z+1,z)
assert expand((z-1)*P.as_expr())==z**5-1 and P.eval(1)!=0 and P.gcd(P.diff()).degree()==0
modes=range(-2,3)
trips=[(j,k,l) for j,k,l in product(modes,repeat=3) if j+k+l==k+2*l==0]
assert trips==[(-1,2,-1),(0,0,0),(1,-2,1)]
def cubic(a):
    p=a+I*sqrt(1-a*a)
    f={-2:1, -1:p.conjugate(),0:1,1:p,2:1}
    return simplify(sum(f[j]*f[k]*f[l] for j,k,l in trips))
assert cubic(1)==3 and simplify(cubic(c)-(106-20*s10)/27)==0
assert cubic(0)==-1
print('factored collision: other two roots bracketed in (-6,0), (0,6); simple endpoint: nontrivial fifth roots')
print('surviving resonance triples:',trips)
print('cubic averages: simple, collision, changed phase:',cubic(1),cubic(c),cubic(0))
