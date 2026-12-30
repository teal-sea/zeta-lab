# Auxiliary rational arithmetic only. Field Q(sqrt(2), sqrt(3), sqrt(5)), exponents mod 2.
# Checks the polynomial identity H = (X - X0)^2 * Q. Not a proof of root brackets
# or of multiplicities on the circle. Squaring is not inverted here.
from fractions import Fraction

def elt(pairs):
    r = {}
    for k, v in pairs:
        v = Fraction(v)
        if v:
            r[k] = r.get(k, Fraction(0)) + v
    return {k: v for k, v in r.items() if v}

def add(p, q):
    return elt(list(p.items()) + list(q.items()))

def neg(p):
    return {k: -v for k, v in p.items()}

def mul(p, q):
    r = {}
    for (a2, a3, a5), ca in p.items():
        for (b2, b3, b5), cb in q.items():
            e2, e3, e5 = a2 + b2, a3 + b3, a5 + b5
            factor = ca * cb
            factor *= Fraction(2) ** (e2 // 2)
            factor *= Fraction(3) ** (e3 // 2)
            factor *= Fraction(5) ** (e5 // 2)
            key = (e2 % 2, e3 % 2, e5 % 2)
            r[key] = r.get(key, Fraction(0)) + factor
    return {k: v for k, v in r.items() if v}

def smul(n, p):
    n = Fraction(n)
    return {k: n * v for k, v in p.items() if n * v}

Z = elt([])
ONE = elt([((0, 0, 0), 1)])
S2 = elt([((1, 0, 0), 1)])
S3 = elt([((0, 1, 0), 1)])
S5 = elt([((0, 0, 1), 1)])
S6 = mul(S2, S3)
S10 = mul(S2, S5)
S15 = mul(S3, S5)

def poly_mul(p, q):
    r = [Z] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] = add(r[i + j], mul(a, b))
    return r

def poly_eq(p, q):
    n = max(len(p), len(q))
    p = p + [Z] * (n - len(p))
    q = q + [Z] * (n - len(q))
    return all(pi == qi for pi, qi in zip(p, q))

X0 = add(S6, neg(S15))                 # sqrt(6) - sqrt(15)
N = add(smul(5, S15), neg(smul(2, S6)))  # 5 sqrt(15) - 2 sqrt(6)
X0_2 = mul(X0, X0)
assert X0_2 == add(smul(21, ONE), neg(smul(6, S10)))

# H(X) = (X - X0)^2 * (3 X^2 + beta X + delta)
beta = add(N, smul(6, X0))
delta = add(smul(-12, ONE), neg(smul(12, S10)))
quad = [delta, beta, smul(3, ONE)]
lin = [mul(X0, X0), neg(smul(2, X0)), ONE]  # (X - X0)^2
prod = poly_mul(lin, quad)

N2 = mul(N, N)
const = add(smul(3, N2), smul(-729, ONE))
H = [const, neg(smul(9, N)), smul(-27, ONE), N, smul(3, ONE)]
assert poly_eq(prod, H)

# Algebraic: Q(X0) and Q(-X0) are nonzero, so the factor (X - X0) in H has
# multiplicity two as a polynomial. This does not place the unsquared roots.
quot = lambda X: add(add(smul(3, mul(X, X)), mul(beta, X)), delta)
assert quot(X0) == smul(45, add(smul(2, ONE), neg(S10)))
assert quot(neg(X0)) == add(smul(12, ONE), neg(smul(15, S10)))
assert quot(X0) != Z and quot(neg(X0)) != Z

# sqrt(10) is nonzero in this field. Not a second-derivative test.
assert S10 != Z

# Integer comparisons only. They do not locate roots of a squared equation.
assert 25 * 15 > 4 * 6
assert 25 * 15 > 18 * 18
assert 225 < 240

assert 135 * 135 == 18225
assert 15 * 64 * 64 == 61440
assert 18225 < 61440
assert 240 > 225

# Cubic means: simple side 3, collision (106 - 20 sqrt(10))/27.
cos2 = smul(Fraction(1, 54), add(smul(79, ONE), neg(smul(20, S10))))
T_simple = smul(3, ONE)
T_coll = add(ONE, smul(2, cos2))
expect = smul(Fraction(1, 27), add(smul(106, ONE), neg(smul(20, S10))))
assert T_coll == expect
assert add(T_coll, neg(T_simple)) == smul(
    Fraction(1, 27), add(smul(25, ONE), neg(smul(20, S10)))
)
assert 25 * 25 != 400 * 10  # 25 - 20 sqrt(10) != 0

# Changed control: same phase 0, top coefficients replaced by 2.
# Triple mean of Y(u) Y(u+s) Y(u+2s), phase 0, integer Fourier coefficients.
def mixed_cubic(c2):
    # frequencies -2,-1,0,1,2 with values c2, 1, 1, 1, c2 at phase 0
    coeff = {-2: c2, -1: 1, 0: 1, 1: 1, 2: c2}
    total = 0
    for m, cm in coeff.items():
        k = -2 * m
        j = m
        if k in coeff and j in coeff:
            total += coeff[j] * coeff[k] * cm
    return total

assert mixed_cubic(1) == 3
assert mixed_cubic(2) == 5  # changed top coefficient; statistic moves
# 5/4 is nonzero. This assert does not separate cosine roots.
assert Fraction(5, 4) != 0
