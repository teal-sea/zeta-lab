#!/usr/bin/env python3
"""Exact scalar dual checks. Archive members are read as data, never executed."""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import hashlib
import json
import os
import tarfile

ROOT = Path(__file__).resolve().parent
EXPECTED = 'e8be39aea5de9a9fd7bb31efd5e5904a3e041b1786d94d5568b4af63b2cb34e4'
P0 = Q(3413914900541438580624509235808381477124808899103359,
       4826245010227457178772530978845119244788120650314257)
T = Q(3565611778673678790271393717091077324800000000000000,
      4826245010227457178772530978845119244788120650314257)
PH = Q('0.7127406684')  # Published Theorem 1, rounded down, not the longer decimal.
U, V = 1-PH, 1-P0

def dec(q, places=18):
    n = q.numerator * 10**places // q.denominator
    return str(n//10**places) + '.' + str(n%10**places).zfill(places)

def a(m):
    return 1-Q(1,m)

def c(m):
    return (1+T*Q(m-2,2))**2

def h(m, lam):
    return 1+lam*Q(m-2,2)

def reject(fn):
    try:
        fn()
    except AssertionError:
        return True
    raise AssertionError('adverse control unexpectedly survived')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    args = parser.parse_args()
    if not os.environ.get('XU_SOURCE'):
        parser.error('Set XU_SOURCE to the SHA-checked Xu v3 .tgz archive')
    archive = Path(os.environ['XU_SOURCE'])
    if archive.suffix != '.tgz':
        parser.error('XU_SOURCE must name a .tgz archive')
    # Authenticate bytes before tar parsing, including for user-supplied paths.
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    if digest != EXPECTED:
        parser.error('archive SHA256 mismatch: expected ' + EXPECTED + ', got ' + digest)
    with tarfile.open(archive) as ar:
        refit_bytes = ar.extractfile('anc/p9a/scratch/refit16.json').read()
        base = json.loads(refit_bytes)['base']
        lam = Q(base['signs'][0],base['den'])
        beta = Q(base['signs'][1],base['den'])
        source = ar.extractfile('anc/p9a/fourth.py').read().decode()
        subspace = ar.extractfile('anc/p9a/subspace.py').read().decode()
        regression = ar.extractfile('anc/p9a/verify_best.py').read().decode()
        # Text anchors identify the multiplier and its scalar, not off-diagonal, normalization.
        assert 'X[0,r]>=O[0,r]' in source
        assert 'const+=lam*O[0,r]' in source
        assert 'S[0,-1]+=lam' in subspace
        assert "check_subspace(read('refit16.json'))" in regression
    assert lam == Q(88394823289,50000000000)
    assert beta == Q(1,10**12)
    assert lam >= Q(2,3) and U < V
    sigma = 1/(6*(c(3)-1))
    blend = U/2 + sigma*(V-U)
    linear_blend = U/2 + (V-U)/(6*T)
    final = U/2
    separate = (1-Q('0.8536823046'))
    count = 0
    for m in range(2,10002):
        # Exact identities. Their factors prove the unbounded tail analytically.
        assert h(m,lam)/2-a(m) == (m-2)*(lam/4-Q(1,2*m))
        assert h(m,lam)/2 >= a(m)
        assert c(m)/2 >= a(m)
        assert a(m) <= Q(1,2)+sigma*(c(m)-1)
        count += 1
    x3 = (V-U)/(c(3)-1)
    x2 = U-x3
    assert x2 >= 0 and x3 >= 0
    assert x2+x3 == U and x2*c(2)+x3*c(3) == V
    assert x2*a(2)+x3*a(3) == blend
    # The square-blend extremizer violates the strengthened higher-degree budget.
    assert x2*h(2,lam)+x3*h(3,lam) > U
    # Optimality witness for both strengthened budgets: all bad labels in doubles.
    assert U*h(2,lam) == U and U*c(2) <= V
    assert U*a(2) == final
    # Wrong slack sign and an adverse smaller multiplier must both be caught.
    bad_sign = reject(lambda: assert_margin(3,-lam))
    weak_lambda = reject(lambda: assert_margin(3,Q(1,2)))
    # With lambda=1/2, a small double-to-triple perturbation of the all-double
    # optimizer really exceeds the final ceiling while respecting both budgets.
    eps = min((V-U)/(c(3)-h(3,Q(1,2))), U/(2*h(3,Q(1,2))))/2
    y2 = U-h(3,Q(1,2))*eps
    assert y2 >= 0 and y2+eps*h(3,Q(1,2)) == U
    assert y2+eps*c(3) <= V
    assert y2/2+eps*a(3) > final
    assert final < blend < linear_blend < separate
    out = {
        'archive_sha256': EXPECTED,
        'refit16_member_sha256': hashlib.sha256(refit_bytes).hexdigest(),
        'lambda_exact': str(lam), 'upper_multiplier_exact': str(beta),
        'published_pH': str(PH), 'p0_exact': str(P0), 't_exact': str(T),
        'higher_mass_budget': str(U), 'square_budget_decimal_floor': dec(V),
        'linear_blend_decimal_floor': dec(linear_blend),
        'square_blend_decimal_floor': dec(blend),
        'strengthened_joint_ceiling_exact': str(final),
        'strengthened_joint_ceiling_decimal_exact': '0.1436296658',
        'published_distinct_loss': str(separate),
        'gain_over_published_distinct_loss_exact': str(separate-final),
        'square_blend_extremizer_labels': {'double':str(x2),'triple':str(x3)},
        'integer_sizes_checked': count,
        'negative_controls_rejected': {'wrong_slack_sign':bad_sign,'lambda_one_half':weak_lambda},
        'changed_control_feasible_excess_exact':str(y2/2+eps*a(3)-final),
        'analytic_transfer_verified_by_this_script':False,
        'upstream_full_dual_recomputed':False,
    }
    print(json.dumps(out,indent=2,sort_keys=True))

def assert_margin(m,lam):
    assert h(m,lam)/2 >= a(m)

if __name__ == '__main__':
    main()
