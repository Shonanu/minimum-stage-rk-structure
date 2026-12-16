"""Polynomial certificates for the two order-8 branches (blueprint Sections 4.3, 4.4 and 6).

Each certificate is an identity 1 = sum_k g_k * f_k over QQ, where the f_k are the
generators defined below, exactly as in the blueprint. The cofactors g_k are stored in
order8_certificates.json. Running this file rebuilds every generator from its definition,
checks that it matches the stored one, and expands each identity.

Requires SymPy only.  Usage:  python -I order8_certificates.py
"""
import json
import os
import sys

import sympy as sp

X, x, w, p, q, d, e, z, r = sp.symbols("X x w p q d e z r")


def I(F):
    """Primitive vanishing at 0."""
    return sp.integrate(sp.expand(F), (X, 0, X))


def B(F):
    """Integral over [0, 1]."""
    return sp.integrate(sp.expand(F), (X, 0, 1))


def M(F):
    """Moment vector (B F, B XF, B X^2 F)."""
    return sp.Matrix([B(F * X**k) for k in range(3)])


def H(m):
    return sp.expand(m[0] * m[2] - m[1] ** 2)


def det3(a, b, c):
    return sp.Matrix.hstack(a, b, c).det()


def prim(expr, *gens):
    """Integer-coefficient, content-free normalization of a polynomial."""
    num, _ = sp.fraction(sp.together(sp.expand(expr)))
    poly = sp.Poly(sp.expand(num), *gens)
    _, poly = poly.clear_denoms()
    _, poly = poly.primitive()
    if poly.LC() < 0:
        poly = -poly
    return poly.as_expr()


def D_fun(f1, f2):
    """D(F) = B[F(X) * int_X^1 (u - f1)(u - f2) du]."""
    T = I((X - f1) * (X - f2))
    return lambda F: B((T.subs(X, 1) - T) * F)


def cramer(forms):
    """Determinant of the coefficient matrix of three forms linear in (1, p, q)."""
    rows = []
    for F in forms:
        Fp = sp.Poly(sp.expand(F), p, q)
        assert Fp.total_degree() <= 1
        rows.append([Fp.coeff_monomial(1), Fp.coeff_monomial(p), Fp.coeff_monomial(q)])
    return sp.Matrix(rows).det()


def generators():
    out = {}
    # ---------------- one-abscissa branch (Section 4.3) ----------------
    n = X * (X - x) * (X - 2 * x)
    Us = sp.expand((X - w) * n)
    Vs = I(n)
    u, v, j, a0, b0 = M(Us), M(Vs), M(X * Us), M(I(Us)), M(I(Vs))
    P = sp.expand((4 * x - 1) * (28 * x**2 - 14 * x + 1))
    m1 = prim(det3(u, v, a0), w, x)                 # linear in w
    m2 = prim(sp.cancel(det3(v, j, a0) / x), w, x)  # linear in w (x != 0 removed)
    al1, be1 = sp.Poly(m1, w).all_coeffs()
    al2, be2 = sp.Poly(m2, w).all_coeffs()
    E = sp.expand(al2 * be1 - al1 * be2)
    out["S1"] = ((x,), [P, E])
    out["S2"] = ((x,), [P, prim(H(v) * H(b0), x)])
    F1 = prim(det3(u, a0, b0), w, x)
    G2 = prim(sp.cancel(det3(j, a0, b0) / x), w, x)
    out["S3"] = ((w, x), [F1, G2, prim(H(u) * H(a0), w, x)])
    # ---------------- several-abscissae branch (Section 4.4) ----------------
    K = 1 + p * X + q * X**2
    L = I(K)
    f = sp.expand(X * (X - d) * K)
    first = sp.cancel(I(X * K).subs(X, d) / d**2)
    out["M1"] = ((p, q, d, e),
                 [prim(B(f * (X - e) * X**k), p, q, d, e) for k in range(3)]
                 + [prim(first, p, q, d), prim(L.subs(X, 1) - L.subs(X, e), p, q, e)])
    R = (2 * X - 1) * (7 * X**2 - 7 * X + 1)
    Rd = sp.expand(R.subs(X, d))
    R2 = sp.expand(sp.cancel((R.subs(X, z) - R.subs(X, d)) / (z - d)))
    Dz = D_fun(z, 1)
    out["M2"] = ((d, z), [Rd, R2, prim(Dz(X**2 * (X - d) ** 2), d, z)])
    out["M3"] = ((d, z), [Rd, R2, prim(cramer([first, Dz(f), Dz(I(X * K))]), d, z)])
    l = (r + 2) / 3
    Drl = D_fun(r, l)
    quad = [prim(B(X**k * (X - d) * (X - e) * (X - r) * (X - l)), d, e, r) for k in (1, 2, 3)]
    out["M4"] = ((d, e, r), quad + [prim(Drl(X**2 * (X - d) ** 2), d, e, r)])
    out["M5"] = ((d, e, r), quad + [prim(cramer([first, Drl(f), Drl(I(X * K))]), d, e, r)])
    return out


def verify(path):
    data = json.load(open(path))
    gens = generators()
    ok = True
    for name, (vars_, fs) in gens.items():
        entry = data[name]
        stored_f = [sp.sympify(s) for s in entry["generators"]]
        stored_g = [sp.sympify(s) for s in entry["cofactors"]]
        same = len(stored_f) == len(fs) and all(sp.expand(a - b) == 0 for a, b in zip(stored_f, fs))
        ident = sp.expand(sum(g * f for g, f in zip(stored_g, fs)) - 1) == 0
        terms = [len(sp.Poly(g, *vars_).terms()) if g != 0 else 0 for g in stored_g]
        print(f"{name}: generators match = {same}, identity 1 = sum g_k f_k holds = {ident}, "
              f"cofactor terms = {terms}")
        ok = ok and same and ident
    print("ALL CERTIFICATES VERIFIED" if ok else "SOME CERTIFICATE FAILED")
    return ok


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    sys.exit(0 if verify(os.path.join(here, "order8_certificates.json")) else 1)
