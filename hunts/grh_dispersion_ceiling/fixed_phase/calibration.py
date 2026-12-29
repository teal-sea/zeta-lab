"""Arithmetic sanity checks for the fixed 9/10 transfer and the linear-data obstruction."""
from fractions import Fraction as Q
if not __debug__:
    raise SystemExit('enable assertions')
h=Q(9,10); lo=1-h; s=h*h/2; K=3*s-h**4/2; V=s-s*s
assert (s,K)==(Q(81,200),Q(17739,20000))
cutoff=V-K*K/7
assert cutoff==Q(360057879,2800000000)
mu=Q(19,20); floor=Q(7,50)
D=V+mu*(V-floor)/(1-mu)
assert s-2*floor==Q(1,8) and D==Q(4319,2000)
P=49*mu/(49*mu+7-K*K/D)
assert P==Q(40209890000,45941817879)>Q(7,8)
assert (7-mu*(1/P-1)*49)*D==K*K
assert (7-mu*(1/Q(7,8)-1)*49)*D<K*K
print('critical energy',cutoff,'target',floor,'conditional p',P)
for i in range(1001):
    u=lo+(h-lo)*Q(i,1000);v2=lo**2+h**2-u**2
    assert v2-(1-u)**2==2*(u-lo)*(h-u)>=0
    assert lo**2<=v2<=h**2
    assert lo**2+h**2-v2==u*u
# The wrong reflection u -> h-u leaks below the known triangle.
assert h-Q(1,4)+Q(1,4)<1
mass=(h*h-lo*lo)/2
assert mass==Q(2,5)
assert 2*(Q(1,2)-mass+mass/2)==Q(3,5)<1
assert (s-mass)/2==lo**2/4==Q(1,400)
print('linear-data minimum',(s-mass)/2,'gap to target',floor-(s-mass)/2)
