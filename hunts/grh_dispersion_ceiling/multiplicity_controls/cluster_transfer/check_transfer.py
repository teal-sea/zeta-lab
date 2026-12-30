"""Small exact controls only. Does not verify zeta moments or asymptotics."""
from fractions import Fraction as Q
from decimal import Decimal, localcontext
import json

p0 = Q(3413914900541438580624509235808381477124808899103359,
       4826245010227457178772530978845119244788120650314257)
p1 = Q(7127406684, 10**10)
t = Q(73879626316, 10**11)  # fixed rational scout near the cited t
assert t > Q(1, 3)
checked = 0
for m in range(2, 1002):
    a = 1 + t * Q(m - 2, 2)
    assert a*a >= 1 + t*(m-2) >= 2*Q(m-1, m)
    u = Q(1, 1000)
    assert (a-u)**2 >= (1-u)**2*a*a
    checked += 1

# Positive-gap derivative fixture: f(x)=x(x-h). Both values vanish,
# f'(0)=-h != 0, and |f'(0)|=h sup|f''|/2.
h = Q(1, 10**30)
f = lambda x: x*(x-h)
assert f(Q(0)) == f(h) == 0
assert abs(-h) == h*2/2 and -h != 0

# Sharpened lower constraint Y_0q >= E q + E_bad[(m-2)/2].
# One half of labels lie in a size-4 block; the other half are good.
bad_mass, good_mass, m = Q(1, 2), Q(1, 2), 4
q_bad, q_good = 1-Q(m, 2), Q(1, 2)
eq = bad_mass*q_bad + good_mass*q_good
y0q = good_mass*q_good
bonus = bad_mass*Q(m-2, 2)
assert y0q == eq + bonus

# Adverse 1: closeness is not exact vanishing of the derivative.
rejected_exact_vanishing = False
try:
    assert -h == 0
except AssertionError:
    rejected_exact_vanishing = True
assert rejected_exact_vanishing

# Adverse 2: a uniform additive o(1) after expanding the square is false
# when m grows. With u=1/L, m=L the square loss stays bounded below.
L = 10000
u = Q(1, L)
a = 1+t*Q(L-2, 2)
loss = a*a-(a-u)**2
rejected_uniform_absolute_loss = False
try:
    assert loss <= 3*u
except AssertionError:
    rejected_uniform_absolute_loss = True
assert rejected_uniform_absolute_loss and loss > Q(7, 10)

# Adverse 3: linear multiplicity price is insufficient if t<1/3.
assert 1+Q(1, 4)*(3-2) < 2*Q(3-1, 3)

# Exact unit-count surrogate: if occupancy in a unit neighborhood <=U,
# then U+1 labels chained by gaps <d with Ud<1 violate that occupancy.
U, d = 100, Q(1, 100000)
xs = [i*d for i in range(U+1)]
assert U*d < 1 and len([x for x in xs if abs(x-xs[0]) < 1]) > U

with localcontext() as ctx:
    ctx.prec = 45
    dec = lambda q: str(Decimal(q.numerator)/Decimal(q.denominator))
    result = {
        'evidence': 'stdlib exact finite controls, not analytic verification',
        'multiplicity_values_checked': checked,
        'positive_gap': str(h),
        't_rational_control': str(t),
        'p0_source_rational_decimal': dec(p0),
        'bad_label_ceiling_safe': dec(1-p1),
        'merger_ceiling_from_p0': dec((1-p0)/2),
        'dual_lower_constraint_bonus': str(bonus),
        'growing_m_square_loss': dec(loss),
        'adverse_cases_rejected': 3,
        'unit_count_contradiction_labels': len(xs),
        'all_assertions_passed': True,
    }
print(json.dumps(result, indent=2, sort_keys=True))
