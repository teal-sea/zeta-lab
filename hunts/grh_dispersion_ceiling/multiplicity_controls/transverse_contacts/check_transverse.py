#!/usr/bin/env python3
"""Exact rational transverse-contact diagnostic, no third-party imports."""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

assert __debug__, 'assertions required'

def mul(p, q):
    r = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i+j] += a*b
    return r

def integ(p, end, power=0):
    return sum(a*end**(j+power+1)/Q(j+power+1) for j,a in enumerate(p))

def show(x):
    return {'exact': str(x), 'decimal': float(x)}

psi = Q(2,5)
k = [1/psi, -1/psi**2]
# Fourier transform of H^2, H = G'/(2*pi).
m = [psi/12, -Q(1,4), Q(0), 1/(6*psi**2)]
# Direct convolution of iz/psi and i(u-z)/psi has these coefficients.
# Integral at a rational u is computed independently by polynomial antiderivative.
for u in [Q(0), psi/7, psi/2, psi]:
    low, high = u-psi/2, psi/2
    conv = ((high**3-low**3)/3-u*(high**2-low**2)/2)/psi**2
    assert conv == sum(a*u**j for j,a in enumerate(m)), 'odd convolution'
I = integ(k, psi, 1)
mean_a = k[0] + 2*I
var_a = 2*integ(mul(k,k), psi, 1)-4*I**2
mean_c = m[0] + 2*integ(m, psi, 1)
var_b = integ(mul(k,k), psi, 3)/2
assert mean_a == Q(1,1)/psi+psi/3
assert var_a == Q(1,6)-psi**2/9
assert mean_c == psi/12-psi**3/60
assert var_b == psi**2/120

# A complete positive joint law for (A,B): bad +/- pair and independent
# signs on good A and B. Good A has an algebraic two-point support.
p, epsilon, b = Q(1,4), Q(1,100), Q(1,20)
a_bad = 2+epsilon
a_good = (mean_a-p*a_bad)/(1-p)
a_good_var = (var_a-p*(a_bad-mean_a)**2-(1-p)*(a_good-mean_a)**2)/(1-p)
b_good_var = (var_b-p*b*b)/(1-p)
assert a_good_var > 0 and b_good_var > 0, 'positive joint law'
assert (a_good-1)**2 > a_good_var and a_good > 1, 'all A above self mass'
assert p*a_bad+(1-p)*a_good == mean_a
assert p*(a_bad-mean_a)**2+(1-p)*((a_good-mean_a)**2+a_good_var) == var_a
assert p*b*b+(1-p)*b_good_var == var_b
# Independent balanced B signs force E B = E AB = 0 on both branches.
# A bad label has A-2=epsilon and |B|=b. Any C completion requires
# E C >= p*b^2/epsilon, contradicting the actual arithmetic first moment.
required_c = p*b*b/epsilon
ceiling = epsilon*mean_c/(b*b)
assert required_c > mean_c and ceiling < p, 'transverse exclusion'
# The all-label self-only inequality still permits this adverse law:
# choose C=B^2/(A-1). Its mean is computed exactly, averaging A signs.
good_inverse = (a_good-1)/((a_good-1)**2-a_good_var)
self_only_c = p*b*b/(a_bad-1)+(1-p)*b_good_var*good_inverse
assert self_only_c < mean_c, 'self-only control must survive'
# Original count-only budgets, with their OWN different g_star kernel:
# x_1=p and all other bad-label masses zero. This is not a joint completion
# of g_star and the present kernel, nor a detector moment completion.
p0 = Q(3413914900541438580624509235808381477124808899103359,
       4826245010227457178772530978845119244788120650314257)
assert p < 1-p0, 'all refitted count-only square budgets'
assert p < Q(2872593316,10**10), 'linear scalar budget'
# Changed adverse case: lowering only transverse amplitude restores completion.
b_changed = Q(1,40)
changed_required = p*b_changed**2/epsilon
assert changed_required < mean_c, 'changed case must survive transverse mean'
# Lesions check the exact deciding inequality, not setup or parse failures.
lesions = 0
for wrong_mean, wrong_b in [(2*mean_c,b), (mean_c,b_changed)]:
    try:
        assert p*wrong_b**2/epsilon > wrong_mean, 'transverse exclusion'
    except AssertionError as exc:
        assert str(exc) == 'transverse exclusion'
        lesions += 1
assert lesions == 2, 'lesions rejected'

out = {
 'psi':str(psi), 'mean_A':show(mean_a), 'variance_A':show(var_a),
 'mean_C':show(mean_c), 'variance_B':show(var_b), 'covariance_AB':'0',
 'bad_label_mass':str(p), 'bad_A':str(a_bad), 'bad_abs_B':str(b),
 'good_A_mean':show(a_good), 'good_A_variance':show(a_good_var),
 'good_B_variance':show(b_good_var),
 'required_mean_C':show(required_c), 'transverse_population_ceiling':show(ceiling),
 'self_only_required_mean_C':show(self_only_c),
 'changed_abs_B':str(b_changed), 'changed_required_mean_C':show(changed_required),
 'changed_case':'not excluded by transverse first-moment budget',
 'expected_lesion_rejections':lesions,
 'evidence':'exact finite moment checks; ordinary analytic proof in README; no zeta simulation',
 'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
}
print(json.dumps(out, indent=2, sort_keys=True))
