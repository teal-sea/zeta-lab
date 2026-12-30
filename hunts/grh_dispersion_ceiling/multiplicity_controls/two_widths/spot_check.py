"""Small numerical acceptance check of the completed-function readout, not a prime truncation or a proof. mpmath."""
import mpmath as m
assert __debug__
m.mp.dps = 18
T = m.mpf(14)
a = m.mpf('0.1')  # illustrative width, not the large-height schedule
R = 4
left, right = T - R*a, 2*T + R*a

def real_completed(width, t):
    s = m.mpc(m.mpf('0.5') + width, t)
    terms = 1/s + 1/(s-1) - m.log(m.pi)/2 + m.digamma(s/2)/2
    return (terms + m.zeta(s,derivative=1)/m.zeta(s)).real

def energy(point):
    return (2*real_completed(a,point) - real_completed(2*a,point))**2

N = 1000
values = [energy(left + (right-left)*j/N) for j in range(N+1)]
def estimate(step):
    v = values[::step]
    return (12*a/(11*m.pi))*(right-left)/(len(v)-1)*(m.fsum(v) - (v[0]+v[-1])/2)
coarse, fine = estimate(2), estimate(1)
loss = 864/(77*m.pi*R**7)
print('T', T, 'a', a, 'R', R, 'bounds', left, right)
print('normalized squared integral, trapezoids 500 and 1000:', m.nstr(coarse,12), m.nstr(fine,12))
print('with tail allowance, numerical only:', m.nstr(fine/(1-loss),12))
# The independent reference is not supplied to the measurement.
count = int(m.nzeros(2*T)) - int(m.nzeros(T))
print('reference label count from mpmath:', count)
assert count == 3 and abs(coarse-fine) < m.mpf('0.001')
assert count <= fine/(1-loss) < count + m.mpf('0.01')
print('PASS: small-height sanity test only; no rigorous quadrature enclosure')
