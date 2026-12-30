"""Check both the transform and the normalization of the accepted paired-shift result."""
from sympy import Matrix, symbols, factorint, expand, eye, zeros
assert __debug__
p,q,X=5,3,10
N=p*q
assert max(p,q)**10 <= X**9 and X**99 <= N**100 < 2**100 * X**99
L2,L13,L17,C2=symbols('L2 L13 L17 C2',positive=True)
def lam(n):
    pp=factorint(n)
    if len(pp)!=1: return 0
    return {2:L2,13:L13,17:L17}[next(iter(pp))]
b=Matrix([lam(N-k)+lam(N+k) for k in (1,2)])
assert b==Matrix([L2,L13+L17])
# Twice the single-shift series: odd k gives zero; at k=2 the odd-prime product is empty.
s=Matrix([0,4*C2]); r=b-s; a=Matrix([1,0]); ones=Matrix([1,1])
H=Matrix([[1,1],[1,-1]])
assert H*H.T==2*eye(2)
terms=(H*a).multiply_elementwise(H*r)/2
assert expand(sum(terms)-a.dot(r))==0 and a.dot(r)==L2
assert expand((H*r).dot(H*r)-2*r.dot(r))==0
def center(v): return v-ones*sum(v)/2
assert expand(terms[1]-center(a).dot(center(r)))==0
assert expand(terms[1]**2-center(a).dot(center(a))*center(r).dot(center(r)))==0
control=ones*sum(r)/2
assert (H*control)[0]==(H*r)[0] and (H*control)[1]==0 and center(control)==zeros(2,1)
wrong=a.dot(b)-sum(s)*sum(a)/2
assert expand(wrong-a.dot(r))==-2*C2
print('p=5 q=3 X=10 K=1; raw pair:',list(b))
print('principal, quadratic:', list(terms))
print('correct sum:',expand(sum(terms)),'; mean-only subtraction bias:',expand(wrong-a.dot(r)))
print('PASS: full-cell Parseval, covariance, sharp Cauchy, flat control')
