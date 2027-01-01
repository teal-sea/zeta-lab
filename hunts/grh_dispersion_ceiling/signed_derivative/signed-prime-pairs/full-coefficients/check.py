#!/usr/bin/env python3
"""Finite exact controls; no analytic estimates are tested."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, gcd, lcm, prod
import sys

LESION = sys.argv[1] if len(sys.argv) > 1 else ''
assert LESION in ('', 'hb-order', 'additive-sign', 'drop-i', 'drop-j', 'ij-not-lcm', 'drop-r', 'endpoint', 'endpoint-budget', 'offset-sign')


def need(ok, label):
    if not ok:
        raise AssertionError(label)


@lru_cache(None)
def factor(n):
    out = []
    p = 2
    while p * p <= n:
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        if k:
            out.append((p, k))
        p += 1
    if n > 1:
        out.append((n, 1))
    return out


@lru_cache(None)
def divisors(n):
    return sorted(prod(a) for a in product(*(tuple(p**e for e in range(k + 1)) for p, k in factor(n))))


@lru_cache(None)
def mu(n):
    f = factor(n)
    return 0 if any(k > 1 for _, k in f) else (-1)**len(f)


def phi(n):
    return prod(p**(k - 1) * (p - 1) for p, k in factor(n))


def convolution(a, b):
    return [0] + [sum(a[d] * b[n//d] for d in divisors(n)) for n in range(1, len(a))]


def folded(seq):
    a, *rest = seq
    for b in rest:
        a = convolution(a, b)
    return a


def add_arrays(a, b, scale):
    return [x + scale*y for x, y in zip(a, b, strict=True)]


def exponent_log(p):
    return Q(3*p+1, 2*p+3)


def log_of(n):
    return sum(k*exponent_log(p) for p,k in factor(n))


def check_hb_and_signed():
    # z=2 and n<=2**7; a shorter order can fail in this window.
    # Exact rational specialization of each prime logarithm and ell.
    N, z, Y, ell, L = 128, 2, 9, Q(13, 7), Q(19, 3)
    vals = list(range(1, N+1))
    logs = [0] + [log_of(n) for n in vals]
    lam = [0] + [exponent_log(factor(n)[0][0]) if len(factor(n)) == 1 else 0 for n in vals]
    one = [0] + [1]*N
    m = [0] + [mu(n) if n <= z else 0 for n in vals]
    b = [0] + [mu(n)*(1-logs[n]/L/Q(3,5))*(1+logs[n]/L) if n <= Y else 0 for n in vals]
    order = 2 if LESION == 'hb-order' else 7
    hb = [0]*(N+1)
    for j in range(1, order+1):
        hb = add_arrays(hb, folded([m]*j+[one]*(j-1)+[logs]), (-1)**(j-1)*comb(order,j))
    need(hb == lam, 'HB full order range')
    reconstructed = add_arrays([0]*(N+1), convolution(hb, logs), -ell)
    c = Q(225, 256)
    reconstructed = add_arrays(reconstructed, folded([hb,logs,logs,b]), -c)
    diagonal = [0]*(N+1)
    series_2 = 0
    for q in vals:
        for s in vals[:N//q]:
            n = q*s
            diagonal[n] -= ell*lam[q]*logs[s]
            for v in vals[:N//n]:
                for t in range(1, min(Y, N//(n*v))+1):
                    term = c*lam[q]*logs[s]*logs[v]*b[t]
                    series_2 += bool(term)
                    diagonal[n*v*t] -= term
    need(reconstructed == diagonal and series_2 > 0 and diagonal[16] != 0, 'full signed convolution')
    print(f'HB and signed convolution: {N} integers (includes prime powers and nonzero four-factor terms)')


def cyclo21(counts):
    # Phi_21(x)=(x^21-1)(x-1)/((x^7-1)(x^3-1)).
    pol = [1,-1,0,1,-1,0,1,0,-1,1,0,-1,1]
    a = [0]*21
    for e, v in counts.items():
        a[e % 21] += v
    for i in range(20, 11, -1):
        q = a[i]
        for j, p in enumerate(pol):
            a[i-12+j] -= q*p
    return tuple(a[:12])


def check_crt():
    # Even nonreal primitive character mod 7: chi(3)=zeta_3.
    f, g, d = 7, 3, 21
    e = {pow(3,k,f): k % 3 for k in range(6)}
    direct = Counter()
    negative = Counter()
    rhs = Counter()
    for t in range(1, d):
        if gcd(t, d) == 1:
            direct[(t-7*e[t % f]) % d] += 1
            negative[(-t-7*e[t % f]) % d] += 1
    direction = 1 if LESION == 'additive-sign' else -1
    for t in range(1,f):
        rhs[(g*t-7*e[t]+direction*7*e[g]) % d] += mu(g)
    need(cyclo21(direct) == cyclo21(rhs) == cyclo21(negative), 'CRT Gauss coefficient/conjugation')
    need(any(cyclo21(rhs)), 'nonzero nonreal fixture')
    print('CRT: even nonreal induced mode, cosine parity and Gauss multiplier (exact mod Phi_21)')


def check_coprimality():
    # Periodic char of order four mod 5 (parity immaterial here),
    # represented exactly by exponent labels in Z/4.
    ep = {k:e for k,e in zip((1,2,4,3), range(4), strict=True)}
    totals = [0]*4
    expanded = [0]*4
    count = 0
    for u,v,r in product(range(1,20),range(2,23),range(3,25)):
        g,f = 7,5
        if gcd(u*v*r, f*g)>1 or not mu(r):
            continue
        count += 1
        w = mu(r)*(2*u-v)*(v+2)*(r-3)
        idx = (ep[u%f]+ep[v%f]-ep[r%f]) % 4
        totals[idx] += w*(gcd(u*v,r)==1)
        ii = (1,) if LESION == 'drop-i' else divisors(gcd(u,r))
        jj = (1,) if LESION == 'drop-j' else divisors(gcd(v,r))
        s = 0
        for i,j in product(ii,jj):
            h = i*j if LESION == 'ij-not-lcm' else lcm(i,j)
            if r % h:
                continue
            up,vp,rp = u//i,v//j,r//h
            factored = (ep[(i*j)%f]-ep[h%f]+ep[up%f]+ep[vp%f]-ep[rp%f]) % 4
            need(factored == idx, 'shifted character phase')
            expanded[factored] += w*mu(i)*mu(j)
            s += mu(i)*mu(j)
        need(s == (gcd(u*v,r)==1), 'two coprimalities and lcm')
    need(expanded == totals and any(totals), 'twisted mobius aggregate')
    print(f'Coprimality: {count} masked triples, two Mobius factors and shifted phase at every triple')


def check_long():
    count = 0
    for d,r,a in ((6,35,11),(35,6,11),(21,10,17)):
        # Compare exponential residue multiplicities before centering, plus
        # center mass in Q. Cosine is the real part of this identity.
        for low,high in ((Q(13,2),Q(173,2)),(0,0),(0,1),(19,96),(20,105)):
            primary = Counter()
            for v in range(int(low)+1, int(high)+1):
                if gcd(v,d*r) == 1:
                    primary[(a*pow(r,-1,d)*v)%d] += 1
            extracted = Counter()
            main = Q(0)
            for h in ((1,) if LESION == 'drop-r' else divisors(r)):
                s,t = Q(low,h), Q(high,h)
                multiplier = a*h*pow(r,-1,d)
                for j in divisors(d):
                    main += Q(mu(h)*mu(j),j)*(t-s)*Q(mu(d),phi(d))
                    for w in range(int(s/j)+1,int(t/j)+1):
                        extracted[(multiplier*j*w)%d] += mu(h)*mu(j)
            native_main = Q(mu(d),d)*(high-low)*sum(Q(mu(h),h) for h in divisors(r))
            need(all(primary[k] == extracted[k] for k in range(d)), 'long variable unit residue multiplicities')
            need(main == native_main, 'long variable complete mean')
            count += 1
    print(f'Long smooth variable: {count} unit-multiplier interval controls with exact center mass')


def check_endpoints():
    total, ties = 0, set()
    for Y in (Q(24),Q(49,2),Q(25),Q(165,7)):
        qlo, qhi = Y/2, Y
        slo, shi = int(qlo)+Q(1,2), int(qhi)+Q(1,2)
        for q in range(1,32):
            need((qlo<q<=qhi) == (slo<q<=shi), 'integer q half-shift')
            # Rational scale in place of T/(2*pi). Freeze inclusive endpoints
            # and directly invert the sharp window before any smoothing.
            for t, m in product((Q(2,3),Q(3,2),Q(2)),range(1,130)):
                direct = q*t < m <= 2*q*t
                reversed_ = m/(2*t) <= q < m/t
                if LESION == 'endpoint':
                    reversed_ = m/(2*t) < q <= m/t
                need(direct == reversed_, 'sharp m/r endpoint reversal')
                if m == q*t:
                    ties.add(('lower',direct))
                if m == 2*q*t:
                    ties.add(('upper',direct))
                total += 1
    need(ties == {('lower',False),('upper',True)}, 'both tie meanings exercised')
    print(f'Sharp endpoints: {total} exact reversals, integer q half-shifts, both ties exercised')


def check_scales():
    for i,j in product(range(1,31), repeat=2):
        h,k = lcm(i,j),gcd(i,j)
        a,b = i//k,j//k
        need(i*j*h == k**3*(a*b)**2, 'gcd/lcm denominator')
        U,V,R,F = map(Q,(53,71,29,13))
        up,vp,rp = U/i,V/j,R/h
        actual = (F*F+vp)*vp*(F*F+up*rp)*up*rp/F/(U*V*R)**2
        scaled = (1+F*F*j/V)*(1/F+F*i*h/(U*R))/(i*j*h)**2
        need(actual == scaled, 'large sieve squared scaling')
        need(all(p <= i*j*h for p in (1, i*h, j, i*j*h)), 'uniform divisor envelope')
    x,y,v,u,h = Q(8,5),Q(3,5),Q(3,5),Q(1,2),Q(16,25)
    edge = Q(11,20)
    eps = Q(1,1000)
    D = edge if LESION == 'endpoint-budget' else edge-eps
    scales = lambda d: (2*d-u-y, d-v, 4*d-x-y)
    need(scales(D) == (-2*eps,-Q(1,20)-eps,-4*eps), '11/20-eps exponent budget')
    need(scales(edge) == (0,-Q(1,20),0), 'zero margins at endpoint')
    need((edge+x-h-y,2*edge-y) == (Q(91,100),Q(1,2)), 'long variable budget')
    need(Q(6,4) < x < Q(7,4), 'HB cutoff budget')
    # Finite stress on normalized greedy grouping, including .50 and <1 cases.
    parts = 0
    for t in product(range(17),repeat=4):
        if sum(t) != 40:
            continue
        picked = next((w for w in t if Q(w,25)>=u),None)
        if picked is None:
            picked = 0
            for w in t:
                picked += w
                if Q(picked,25) >= u:
                    break
        need(u <= Q(picked,25)<=1 and x-Q(picked,25)>=v, 'greedy partition')
        parts += 1
    print(f'Exponent and sieve budgets: 900 exact shifts, {parts} partition fixtures, endpoint saturation')


def check_offset():
    # Finite reindexing test with a rational T/(2*pi) stand-in; finite offset
    # is intentionally nonzero. The analytic saving is not tested here.
    Y, D, scale = 35, 4, Q(3, 2)
    taper = lambda q: Q(Y-q, Y)*(1+Q(q, Y))
    array = lambda m: (-1)**m * (m+1)
    by_q = sum(
        Q(mu(q),q*phi(q))*taper(q)*array(m)*mu(d)
        for q,m in product(range(Y//2+1,Y+1),range(1,106))
        if mu(q) and gcd(m,q)==1 and scale*q < m <= 2*scale*q
        for d in divisors(q) if D<d<=2*D
    )
    by_d = sum(
        Q(mu(d) if LESION=='offset-sign' else mu(r),d*phi(d)*r*phi(r))*taper(d*r)*array(m)
        for d,r,m in product(range(D+1,2*D+1),range(1,Y+1),range(1,106))
        if mu(d) and gcd(m,d)==1 and gcd(r,m*d)==1
        and Q(Y,2*d)<r<=Q(Y,d) and m/(2*scale*d)<=r<m/(scale*d)
    )
    need(by_q == by_d != 0, 'offset sign and exact reindex')
    for r in range(1,128):
        need(Q(r,phi(r)) == sum(Q(mu(j)**2,phi(j)) for j in divisors(r)), 'offset totient Euler expansion')
    for G in (1,6,35,72):
        for n in range(1,128):
            need(mu(n)*(gcd(n,G)==1) == sum(mu(n//b) for b in divisors(n)
                if all(G%p==0 for p,_ in factor(b))), 'offset restricted Mobius convolution')
    print('Offset: nonzero finite band reindexed exactly; 635 totient and restricted Mobius identities')


if __name__ == '__main__':
    for check in (check_hb_and_signed, check_crt, check_coprimality, check_long, check_endpoints, check_scales, check_offset):
        check()
    print('PASS: finite exact controls only')
