"""Independent checks of the kernel identities used in the two-width readout."""
from sympy import symbols, integrate, simplify, factor, pi, oo, Rational as R
assert __debug__
x = symbols('x', real=True)
j = 2/(1+x*x) - 2/(4+x*x)
assert simplify(j-6/((1+x*x)*(4+x*x))) == 0
energy = integrate(j*j,(x,-oo,oo))
assert energy == 11*pi/12
assert simplify((R(72,7)/energy)-864/(77*pi))==0
D = 11*(x*x+4)*(x*x+9)*(x*x+16)
new = factor(pi*(8/(4+x*x) - 12/(9+x*x) + 4/(16+x*x))/energy)
old = 4/(4+x*x)
assert simplify(new-144*(x*x+44)/D)==0
assert simplify(old-new-4*x*x*(11*x*x+239)/D)==0
assert new.subs(x,0)==old.subs(x,0)==1
assert new.subs(x,10)==R(648,452023)
assert new.subs(x,5)>new.subs(x,10)  # double the width, fix the physical gap
print('single-site squared integral for a=1:', energy)
print('normalized overlap:',new)
print('one width minus two:',factor(old-new))
for gap in [0,R(1,10),1,3,5,10,20]:
    s,t = old.subs(x,gap),new.subs(x,gap)
    print('gap in widths',gap, 'single',float(s), 'two',float(t), 'ratio', float(s/t))
print('PASS: energy, explicit tail factor, overlap comparison, width control')
