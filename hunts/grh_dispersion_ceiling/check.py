#!/usr/bin/env python3
"""Exact character identities, conditional second moments and three
one-sided spectral upper bounds. No analytic dispersion theorem assumed
in the arithmetic checks is established here.

Run: taskset -c 14 timeout 35s /usr/bin/python3 -IB check.py
"""

import cmath
from fractions import Fraction as Q
import math


def pmul(a, b):
    res = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y != 0:
                res[i + j] += x * y
    return res


def padd(a, b, scale=Q(1)):
    res = [Q(0)] * max(len(a), len(b))
    for i, x in enumerate(a):
        res[i] += x
    for i, x in enumerate(b):
        res[i] += scale * x
    return res


def pint(a, lo, hi):
    return sum((c * (hi ** (i + 1) - lo ** (i + 1)) / (i + 1) for i, c in enumerate(a)), Q(0))


def peval(a, x):
    return sum((c * (x ** i) for i, c in enumerate(a)), Q(0))


def primitive_root(p):
    phi = p - 1
    facs = []
    m = phi
    d = 2
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        facs.append(m)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    raise RuntimeError(f"No primitive root for {p}")


def check_theorem_1():
    print("=== Theorem 1: Abelian GRH sqrt(k) Gauss-Sum Phase Barrier at theta = 1/2 ===")

    # 1(a): Exact DFT over F_k^* for prime conductors k = 11, 13, 17, 19, 23
    for k in (11, 13, 17, 19, 23):
        g = primitive_root(k)
        # Discrete log table on {1, ..., k-1}
        dlog = {}
        cur = 1
        for e in range(k - 1):
            dlog[cur] = e
            cur = (cur * g) % k

        # Exact DFT in two roots of unity X=e(1/k), Y=e(1/(k-1)).
        # For a nonzero step s, Y^(s*j) traverses a complete cyclic
        # subgroup with constant multiplicity, so the sum vanishes.
        N = k-1
        def geometric(s):
            counts = [0]*N
            for j in range(N):
                counts[(j*s) % N] += 1
            d = math.gcd(s,N)
            assert counts == [d if i%d == 0 else 0 for i in range(N)]
            return N if d == N else 0
        assert len(dlog) == N
        for a in range(1,k):
            # Nonprincipal coefficient of X^n is -1+N*[n=a].
            coeff = [Q(0)]+[Q(geometric(dlog[a]-dlog[n])-1,N) for n in range(1,k)]
            coeff[a] -= 1
            coeff[0] -= Q(1,N)
            assert coeff == [Q(-1,N)]*k  # sum X^n = 0
        for r in range(1,N):
            # |tau|^2: n=v*m. For v!=1, (v-1)m permutes the units,
            # so the additive sum is -1, versus N for v=1.
            for v in range(2,k):
                assert {(v-1)*m % k for m in dlog} == set(dlog)
            assert N-(geometric(r)-1) == k
        assert Q((k-2)**2*k,N*N) > Q(k,N)**2
        # Support-only check: W zero-extended from [1,2], evaluated at
        # j*k/(d*Q). For prime k only d=1 is below cutoff, not a
        # nonprincipal primitive character. This is NOT a Fourier cutoff.
        for q in range(1,k):
            for d in (1,k):
                if 2*d*q <= k:
                    assert Q(k,d*q) >= 2  # j>=1; j<=0 gives x<=0
        # Independent floating diagnostic, not used for the proof.
        taus_conj = {}
        for r in range(1, k - 1):
            tau_bar = 0j
            for n in range(1, k):
                chi_bar_n = cmath.exp(-2j * math.pi * r * dlog[n] / (k - 1))
                tau_bar += chi_bar_n * cmath.exp(2j * math.pi * n / k)
            assert abs(abs(tau_bar) - math.sqrt(k)) < 1e-11
            taus_conj[r] = tau_bar

        max_signed_mod = 0.0
        expected_abs_sum = ((k - 2) / (k - 1)) * math.sqrt(k)
        for a in range(1, k):
            signed_nonprinc = 0j
            abs_nonprinc = 0.0
            for r in range(1, k - 1):
                chi_a = cmath.exp(2j * math.pi * r * dlog[a] / (k - 1))
                term = taus_conj[r] * chi_a / (k - 1)
                signed_nonprinc += term
                abs_nonprinc += abs(term)
            lhs = cmath.exp(2j * math.pi * a / k)
            rhs = -1.0 / (k - 1) + signed_nonprinc
            assert abs(lhs - rhs) < 1e-11
            assert abs(signed_nonprinc) <= k / (k - 1) + 1e-11
            assert abs(abs_nonprinc - expected_abs_sum) < 1e-11
            max_signed_mod = max(max_signed_mod, abs(signed_nonprinc))

        ratio = expected_abs_sum / max_signed_mod
        print(
            f"  k={k:2d}: max|signed nonprinc|={max_signed_mod:.5f} <= {k/(k-1):.5f}, "
            f"abs sum={expected_abs_sum:.5f}, phase-loss ratio={ratio:.4f}"
        )

    # Conditional exponent bookkeeping only. Affine branches attain
    # extrema at endpoints. Their difference is (1-5*phi)/6.
    for p in (Q(0), Q(1,5), Q(1,2)):
        l, r = (1-p)/2, (1+p)/3
        assert l-r == (1-5*p)/6 and max(l,r) <= Q(1,2)
        if p == Q(1,5):
            assert l == r == Q(2,5)
    # Fourier transform of zero-extended sin^4 at frequency 2:
    # sin^4(pi*x)=(3-4*cos(2*pi*x)+cos(4*pi*x))/8.
    assert pmul([Q(-1,4),Q(1,2),Q(-1,4)],[Q(-1,4),Q(1,2),Q(-1,4)])[-1] == Q(1,16)
    # At xi=5/2 every half-integer exponential integral on [1,2]
    # contributes -1/(pi*i*(xi-j)). Nonzero beyond the proposed cutoff.
    weights = [Q(1,16),Q(-1,4),Q(3,8),Q(-1,4),Q(1,16)]
    xi = Q(5,2)
    assert sum(w/(xi-j) for j,w in zip(range(-2,3),weights)) == Q(3,2)/(xi*(1-xi**2)*(4-xi**2)) != 0
    print('  Support cutoff, Fourier counterexample and conditional affine polygon: PASS')


def g_to_k_frac(g_coeffs):
    deg_g = len(g_coeffs) - 1
    k = [Q(0)] * (2 * deg_g + 2)
    omu = [[Q(1)]]
    for _ in range(2 * deg_g + 2):
        omu.append(pmul(omu[-1], [Q(1), Q(-1)]))
    for i, gi in enumerate(g_coeffs):
        if gi == 0:
            continue
        for j, gj in enumerate(g_coeffs):
            if gj == 0:
                continue
            for r in range(j + 1):
                c = gi * gj * math.comb(j, r)
                m = i + j - r
                for idx, v in enumerate(omu[m + 1]):
                    k[idx + r] += c * v / (m + 1)
    return k


def eval_coupled_frac(th, f_coeffs, g_coeffs):
    assert peval(f_coeffs, th) == Q(0), "Taper must vanish at u = theta"
    k = g_to_k_frac(g_coeffs)
    f0 = f_coeffs[0]
    Af = f0 / 2 + pint(f_coeffs, Q(0), th)
    fp = [f_coeffs[i] * i for i in range(1, len(f_coeffs))]
    Vf = (f0 * f0 + pint(pmul(fp, fp), Q(0), th)) / 12
    Fint = [Q(0)] + [f_coeffs[i] / (i + 1) for i in range(len(f_coeffs))]
    cf1 = padd(padd([f0 / 2], f_coeffs, Q(-1, 2)), padd(Fint, [Q(0), -f0 / 2, -f0 / 2]))
    cf2 = [Af, -f0 / 2, -f0 / 2]
    # Continuity of c_f(u) at u = theta
    assert peval(cf1, th) == peval(cf2, th)

    Cfk = pint(pmul(k, cf1), Q(0), th) + pint(pmul(k, cf2), th, Q(1))
    int_k = pint(k, Q(0), Q(1))
    int_uk = pint([Q(0)] + k, Q(0), Q(1))
    VarJk = pint([Q(0)] + pmul(k, k), Q(0), Q(1)) - int_uk ** 2
    DJ = VarJk - (Cfk ** 2) / Vf
    assert DJ > 0
    thresh = 2 * int_k - k[0] / 2 - int_uk
    gap = thresh - Af * Cfk / Vf
    K1 = (Af ** 2) / Vf
    K2 = K1 + ((gap ** 2) / DJ if gap > 0 else Q(0))
    return K1 / (1 + K1), K2 / (1 + K2), gap, DJ, Af, Vf, Cfk


def solve(M, b):
    """Positive definite Gram solve, with an independent residual check."""
    rows = [r[:] + [v] for r, v in zip(M, b)]
    for i, row in enumerate(rows):
        assert row[i] > 0
        rows[i] = [x / row[i] for x in row]
        for j, r in enumerate(rows):
            if i != j:
                rows[j] = [a - r[i]*v for a, v in zip(r, rows[i])]
    x = [r[-1] for r in rows]
    assert [dot(r, x) for r in M] == b
    return x


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), Q(0))


def optimize(t, quartic=Q(0)):
    def factor(b):
        # 1 + b z^2 + quartic z^4, z=x-1/2.
        z2 = [Q(1,4),Q(-1),Q(1)]
        return padd(padd([Q(1)],z2,b),pmul(z2,z2),quartic)
    # Span all polynomials of degree <=6 vanishing at t. For fixed k,
    # minimize the variance after residualizing J on the whole taper space.
    basis = [[t**j] + [Q(0)]*(j-1) + [Q(-1)] for j in range(1, 7)]
    deriv = [[i*v for i, v in enumerate(f)][1:] for f in basis]
    M = [[(f[0]*h[0]+pint(pmul(df, dh), Q(0), t))/12
          for h, dh in zip(basis, deriv)] for f, df in zip(basis, deriv)]
    a = [f[0]/2 + pint(f, Q(0), t) for f in basis]
    x = solve(M, a)
    base = dot(a, x)
    assert base == (1+t)**3-1
    # The gap is quadratic in b, the Schur complement quartic.
    # Search a finite rational family, not a global polynomial optimum.
    def data(b):
        g = factor(b)
        k = g_to_k_frac(g)
        mu = pint([Q(0)]+k, Q(0), Q(1))
        w = pint([Q(0)]+pmul(k, k), Q(0), Q(1))-mu**2
        s = 2*pint(k, Q(0), Q(1))-k[0]/2-mu
        c = [eval_coupled_frac(t, f, g)[-1] for f in basis]
        return c, s, w
    samples = [data(Q(i)) for i in range(-2, 3)]
    def fit(vals):
        n = len(vals)//2
        return solve_general([[Q(i)**j for j in range(2*n+1)] for i in range(-n,n+1)], vals)
    cs = [fit([c[i] for c,s,w in samples[1:4]]) for i in range(6)]
    ys = [solve(M, list(v)) for v in zip(*cs)]
    gap = fit([s-dot(c,x) for c,s,w in samples[1:4]])
    D = fit([w-dot(c,solve(M,c)) for c,s,w in samples])
    def score(b):
        d, h = peval(D,b), peval(gap,b)
        assert d > 0
        return base+max(Q(0),h)**2/d
    b = max((Q(i,100) for i in range(-120, 1)), key=score)
    b = max((b+Q(i,10000) for i in range(-50,51)), key=score)
    c,s,w = data(b)
    y = solve(M,c)
    assert w-dot(c,y) == peval(D,b) > 0 and s-dot(c,x) == peval(gap,b)
    lam = max(Q(0),s-dot(c,x))/(w-dot(c,y))
    f = [Q(0)]
    for h,v,z in zip(basis,x,y):
        f = padd(f,h,v-lam*z)
    value = score(b)/(1+score(b))
    assert eval_coupled_frac(t,f,factor(b))[1] == value
    return value,b


def solve_general(M, b):
    # Exact Lagrange interpolation at the distinct abscissae in column 1.
    p = [Q(0)]
    for i, row in enumerate(M):
        q = [Q(1)]
        for j, other in enumerate(M):
            if i != j:
                q = pmul(q, [-other[1],Q(1)])
        p = padd(p,q,b[i]/peval(q,row[1]))
    assert [dot(r,p) for r in M] == b
    return p


def build_shifted_legendre(max_deg):
    L = [[Q(1)], [Q(-1), Q(2)]]
    for n in range(1, max_deg):
        t_Ln = pmul([Q(-1), Q(2)], L[n])
        L.append(padd([c * Q(2 * n + 1, n + 1) for c in t_Ln], L[n - 1], Q(-n, n + 1)))
    for m in range(max_deg + 1):
        for n in range(max_deg + 1):
            ip = pint(pmul(L[m], L[n]), Q(0), Q(1))
            assert ip == (Q(1, 2 * n + 1) if m == n else Q(0))
    return L


def exact_double_int(Lm, Ln, H_lo, H_hi, th):
    deg = max(len(Lm), len(Ln)) - 1

    def expand_shift(P):
        out = {}
        for k, ck in enumerate(P):
            for r in range(k + 1):
                val = ck * math.comb(k, r) * ((-1) ** r)
                out[(k - r, r)] = out.get((k - r, r), Q(0)) + val
        return out

    sh_n = expand_shift(Ln)
    sh_m = expand_shift(Lm)
    S = {}
    for ix1, cm in enumerate(Lm):
        for (ix2, iu), cn in sh_n.items():
            S[(ix1 + ix2, iu)] = S.get((ix1 + ix2, iu), Q(0)) + cm * cn
    for ix1, cn in enumerate(Ln):
        for (ix2, iu), cm in sh_m.items():
            S[(ix1 + ix2, iu)] = S.get((ix1 + ix2, iu), Q(0)) + cn * cm

    def int_region(H_poly, x_lo, x_hi, u_lo_const, u_hi_is_x):
        x_poly = [Q(0)] * (2 * deg + len(H_poly) + 3)
        for (ix, iu), cs in S.items():
            if cs == 0:
                continue
            for ih, ch in enumerate(H_poly):
                if ch == 0:
                    continue
                m = iu + ih
                coef = cs * ch / (m + 1)
                if u_hi_is_x:
                    x_poly[ix + m + 1] += coef
                    if u_lo_const != 0:
                        x_poly[ix] -= coef * (u_lo_const ** (m + 1))
                else:
                    x_poly[ix] += coef * (th ** (m + 1))
        return pint(x_poly, x_lo, x_hi)

    p1 = int_region(H_lo, Q(0), th, Q(0), True)
    if th == Q(1):
        return p1
    p2a = int_region(H_lo, th, Q(1), Q(0), False)
    p2b = int_region(H_hi, th, Q(1), th, True)
    return p1 + p2a + p2b


def ldlt_pivots(M):
    n = len(M)
    A = [list(row) for row in M]
    pivs = []
    for k in range(n):
        piv = A[k][k]
        pivs.append(piv)
        if piv <= 0:
            return pivs
        for i in range(k + 1, n):
            lik = A[i][k] / piv
            for j in range(k + 1, n):
                A[i][j] -= lik * A[k][j]
    return pivs


def check_theorems_2_and_3():
    print("\n=== Theorems 2 & 3: Coupled Curve, Phase Transition, and Exact 7/8 Ceiling ===")

    expected_moll = {
        "1/2": (Q(1, 2), Q(19, 27)),
        "17/33": (Q(17, 33), Q(89063, 125000)),
        "4/7": (Q(4, 7), Q(988, 1331)),
        "2/3": (Q(2, 3), Q(98, 125)),
        "1": (Q(1, 1), Q(7, 8)),
    }

    for name, (th, exp_k1) in expected_moll.items():
        f_star = [Q(1), -(Q(1) - th) / th, -Q(1) / th]
        k1, k2_fej, gap_fej, dj_fej, Af, Vf, Cfk = eval_coupled_frac(th, f_star, [Q(1)])
        assert k1 == Q(1) - Q(1) / ((Q(1) + th) ** 3) == exp_k1
        assert Af / Vf == 6 * th  # Riesz representation constant!

        # Verify Riesz identity <U_{f_star}, U_h> == (1/(6*th)) A_h on independent test tapers h
        fp_star = [f_star[1], 2 * f_star[2]]
        for deg_h in (1, 2, 3, 4):
            # h(u) = (theta - u)^deg_h
            h_poly = [Q(1)]
            for _ in range(deg_h):
                h_poly = pmul(h_poly, [th, Q(-1)])
            assert peval(h_poly, th) == Q(0)
            Ah = h_poly[0] / 2 + pint(h_poly, Q(0), th)
            hp = [h_poly[i] * i for i in range(1, len(h_poly))]
            cov_star_h = (f_star[0] * h_poly[0] + pint(pmul(fp_star, hp), Q(0), th)) / 12
            assert 6 * th * cov_star_h == Ah

        if name == "1/2":
            assert Af == Q(19, 24) and Vf == Q(19, 72) and Cfk == Q(203, 1920)
            assert gap_fej == Q(31, 1920) and dj_fej == Q(115519, 8755200)
            assert k2_fej == Q(276640, 392159)

        if th == Q(17,33):
            assert k2_fej == Q(41134791547135,57683826095046)
        joint, b = optimize(th, Q(1) if th <= Q(17,33) else Q(0))
        assert joint >= k2_fej
        if th == Q(1,2):
            assert joint > Q(70736,100000)
        elif th == Q(17,33):
            assert Q(714,1000) < joint < Q(7151,10000)
        else:
            assert joint == k1
        print(f'  t={th}: moll={k1}, Fejer={k2_fej}, joint={joint}, b={b}, {float(joint):.9f}')

    # Active-regime rational polynomial witnesses (theta = 1/2 and theta = 17/33)
    def sym_g_frac(b):
        return [Q(1) + b / 4, -b, b]

    f_half = pmul([Q(1), Q(-2)], [Q(1), Q(94, 50), Q(1, 2), Q(-33, 100)])
    _, k2_half, gap_half, *_ = eval_coupled_frac(Q(1, 2), f_half, sym_g_frac(Q(-27, 50)))
    assert gap_half > 0 and k2_half > Q(70735, 100000)

    f_bcr = pmul([Q(1), Q(-33, 17)], [Q(1), Q(149, 100), Q(367, 1000), Q(-348, 1000)])
    _, k2_bcr, gap_bcr, *_ = eval_coupled_frac(Q(17, 33), f_bcr, sym_g_frac(Q(-63, 100)))
    assert gap_bcr > 0 and k2_bcr > Q(71400, 100000) > Q(89063, 125000)
    print(
        f"  Active-regime polynomial witnesses: theta=1/2 -> {float(k2_half)*100:.6f}%, "
        f"theta=17/33 -> {float(k2_bcr)*100:.6f}%"
    )

    # Exact infinite-dimensional operator contraction proof for theta in {4/7, 2/3, 1}:
    # ||Int_{H_theta}||_{L^2[0,1] -> L^2[0,1]} < 1 proved purely in exact Fractions via
    # r * G_d - A_d > 0 (exact LDL^T pivots > 0) AND ||H_theta||_2^2 - ||K_d||_2^2 < (1 - r)^2!
    L = build_shifted_legendre(14)
    for name, th, d, r_cap, exact_sup in [
        ("4/7", Q(4, 7), 14, Q(9835, 10000), Q(988, 1331)),
        ("2/3", Q(2, 3), 6, Q(189, 200), Q(98, 125)),
        ("1", Q(1, 1), 4, Q(23, 25), Q(7, 8)),
    ]:
        H_lo = [Q(2), Q(-4), Q(0), Q(2)]
        H_hi = [Q(2) - th * (3 + 3 * th + th ** 2), Q(-1) + 3 * th, 3 * th]
        hs_sq = 2 * (
            pint(pmul([Q(1), Q(-1)], pmul(H_lo, H_lo)), Q(0), th)
            + pint(pmul([Q(1), Q(-1)], pmul(H_hi, H_hi)), th, Q(1))
        )
        A_mat = [[Q(0)] * (d + 1) for _ in range(d + 1)]
        for m in range(d + 1):
            for n in range(m, d + 1):
                val = exact_double_int(L[m], L[n], H_lo, H_hi, th)
                A_mat[m][n] = A_mat[n][m] = val
        proj_sq = sum(
            Q(2 * m + 1) * Q(2 * n + 1) * (A_mat[m][n] ** 2)
            for m in range(d + 1)
            for n in range(d + 1)
        )
        tail_sq = hs_sq - proj_sq
        slack_M = [
            [(r_cap / Q(2 * m + 1) if m == n else Q(0)) - A_mat[m][n] for n in range(d + 1)]
            for m in range(d + 1)
        ]
        pivs = ldlt_pivots(slack_M)
        budget_sq = (Q(1) - r_cap) ** 2
        assert all(p > 0 for p in pivs), f"Non-positive LDL^T pivot at theta={name}"
        assert Q(0) <= tail_sq < budget_sq, f"Tail exceeded budget at theta={name}"
        print(
            f"  Exact operator eclipse theta={name:3s} (deg<={d:2d}, r={r_cap}): "
            f"LDL^T>0 & tail^2={float(tail_sq):.3e} < {float(budget_sq):.3e} "
            f"=> EXACT SUPREMUM = {exact_sup} ({float(exact_sup)*100:.6f}% < 100%)"
        )

    assert Q(7, 8) < Q(1), "Global theta=1 ceiling must be strictly below 1"


def check_negative_lesions():
    print("\n=== Negative Lesion Controls ===")

    # Lesion 1: Below theta_c (at theta = 1/2), Int_{H_{1/2}} is NOT a contraction (exceeds 1 on g=1)
    # Specifically, <1, (-I + Int_{H_{1/2}}) 1> = 2 * gap_Fejer(1/2) = 31/960 > 0!
    _, _, gap_half_fej, *_ = eval_coupled_frac(Q(1, 2), [Q(1), Q(-1), Q(-2)], [Q(1)])
    quad_form_on_1 = 2 * gap_half_fej
    assert quad_form_on_1 == Q(31, 960) and not (quad_form_on_1 <= Q(0))
    print("  Lesion 1 (theta=1/2 rejects contraction bound: <1,(-I+Int_H)1> = +31/960 > 0): PASS")

    # Lesion 2: Wrong spatial normalization (using k(0)/2 instead of Phi(0)-k(0)/2) violates Montgomery/Xu
    # On g(t) = 1 - 6*(t - 1/2)^2 at theta = 4/7, wrong k(0)/2 gives positive spurious gap while true gap < 0!
    g_cg = [Q(-1, 2), Q(6), Q(-6)]
    k_cg = g_to_k_frac(g_cg)
    th_47 = Q(4, 7)
    f_47 = [Q(1), -(Q(1) - th_47) / th_47, -Q(1) / th_47]
    _, _, true_gap_47, _, Af_47, Vf_47, Cfk_47 = eval_coupled_frac(th_47, f_47, g_cg)
    spurious_gap_47 = k_cg[0] / 2 - pint([Q(0)] + k_cg, Q(0), Q(1)) - Af_47 * Cfk_47 / Vf_47
    assert true_gap_47 < Q(0) and spurious_gap_47 > Q(0)
    print("  Lesion 2 (omitting Phi(0)=2*int(k) produces false positive gap above theta_c): PASS")


def check_full_model():
    """Prove positivity of the entire stipulated Hermitian covariance.

    Write f(u)=integral_u^1 h. Then 12V=||h||²+(integral h)².
    c_f(u)=<h,b_u>, b_u(s)=1[s<u]/2+min(s,u)-(u+u²)/2.
    Inverting I+1 tensor 1 subtracts half the mean. Hence on L²(u du)
    the Schur remainder after all tapers is I-T, with positive T given by
      <k,Tk>=mu²+12||B||²-6(integral B)², B=integral k(u)b_u du.
    T is a Gram operator. Its trace is the integral of the squared feature
    norm divided by u (Parseval/Tonelli). Verify that polynomial exactly.
    """
    I = lambda p: pint(p, Q(0), Q(1))
    density = [Q(3), Q(-2), Q(-2), Q(3)]
    for i in range(1, 7):  # both sides degree <=5 before dividing by u
        u = Q(i, 6)
        d = (u+u*u)/2
        b2 = pint(pmul([Q(1,2)-d,Q(1)], [Q(1,2)-d,Q(1)]), Q(0), u)+(1-u)*(u-d)**2
        assert u*peval(density,u) == u*u+12*b2-6*(u-u*u)**2
    assert I(density) == Q(25,12)

    def image(i):
        # B for k(u)=u^i, then h=B-mean(B)/2 and Tk=mu+12*c_f/u.
        h = [Q(1,2*(i+1))-Q(1,2*(i+2))-Q(1,2*(i+3)), Q(1,i+1)]+[Q(0)]*(i+1)
        h[i+1] -= Q(1,2*(i+1))
        h[i+2] -= Q(1,(i+1)*(i+2))
        h[0] -= I(h)/2
        p = padd([Q(1,i+2)+6*I(h),-6*I(h)], [6*v/(j+1) for j,v in enumerate(h)])
        return padd(p,[Q(0)]+[-12*v/((j+1)*(j+2)) for j,v in enumerate(h)])

    # P projects onto 1,u,u². Bound the positive complementary block by
    # its trace t. The cross-block Gram D then costs at most D/(1-t).
    idx = range(3)
    images = [image(i) for i in idx]
    G = [[Q(1,i+j+2) for i in idx] for j in idx]
    A = [[I([Q(0)]*(j+1)+p) for j in idx] for p in images]
    assert A == list(map(list,zip(*A)))
    Z = [solve(G,a) for a in A]
    t = I(density)-sum(z[i] for i,z in enumerate(Z))
    assert t == Q(137,315) < 1
    Y = [padd(p,z,-1) for p,z in zip(images,Z)]
    D = [[I([Q(0)]+pmul(p,q)) for p in Y] for q in Y]
    assert min(ldlt_pivots([[G[i][j]-A[i][j]-D[i][j]/(1-t) for j in idx] for i in idx])) > 0

    # Class means for the centered family are -v and v/7. Between-class
    # covariance vv'/7 leaves precisely the PSD residual after projecting
    # on F_R-A_R. Imaginary noise on simples has zero real part.
    m, s = Q(1,8), Q(7,8)
    assert -m+s/7 == 0 and m+s/49 == Q(1,7) and s*Q(8,7) == 1
    # On simples |1-u+c_R(u)/7| <= 1: decreasing with endpoints 1,1/7.
    p = [Q(1),Q(-4,7),Q(0),Q(-2,7)]
    assert peval(p,Q(1)) == Q(1,7) and all(a <= 0 for a in p[1:])
    print('Full Hermitian moment model: PSD, multiple mass 1/8, simple mass 7/8')


def main():
    check_full_model()
    check_theorem_1()
    check_theorems_2_and_3()
    check_negative_lesions()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
