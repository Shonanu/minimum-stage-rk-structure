"""Polynomial certificates for the direct order-7 proof (blueprint Section 5 and Section 6).

Two kinds of certificate are stored in order7_certificates.json:
  * "unit":      1 = sum_k g_k * f_k over QQ, so the f_k have no common zero;
  * "divisible": each listed polynomial E equals Q * P(t), so E vanishes at every root of P.

Here P(X) = 4 - 30X + 60X^2 - 35X^3. In the one-node branch x = t/2 and
w = W(t) = (-39 + 241t - 210t^2)/19. Running this file rebuilds every polynomial from its
definition, compares it with the stored one, and checks every identity.

Requires SymPy only.  Usage:  python -I order7_certificates.py
"""
import json
import os
import sys

import sympy as sp

X, Y, a, d, f, t = sp.symbols("X Y a d f t")


def P(u):
    return 4 - 30 * u + 60 * u**2 - 35 * u**3


def B(F):
    """Integral over [0, 1]."""
    return sp.integrate(sp.expand(F), (X, 0, 1))


def prim(expr, *gens):
    """Integer-coefficient, content-free normalization of a polynomial."""
    num, _ = sp.fraction(sp.together(sp.expand(expr)))
    poly = sp.Poly(sp.expand(num), *gens)
    _, poly = poly.clear_denoms()
    _, poly = poly.primitive()
    if poly.LC() < 0:
        poly = -poly
    return poly.as_expr()


def Lf(g, ff):
    """L_f(g) = int_0^1 (1 - X)(1 + X - 2f) g(X) dX."""
    return B((1 - X) * (1 + X - 2 * ff) * g)


def one_node():
    """Quantities of the one-node branch, as polynomials in t (with x = t/2, w = W(t))."""
    x = t / 2
    W = (-39 + 241 * t - 210 * t**2) / 19
    G = X * (X - x) * (X - t) * (X - W)
    m = [B(X**j * G) for j in range(3)]
    lam = 3 - sp.Rational(35, 2) * t + sp.Rational(245, 12) * t**2
    cubic = sp.expand(x**3 * P(Y) - Y * (Y - t) ** 2 * P(x)
                      + (15 * t**2 - 15 * t + 4) * (Y - x) * (Y - t) * (Y - W))
    cubic_coeffs = [prim(cf, t) if cf != 0 else sp.Integer(0)
                    for cf in sp.Poly(cubic, Y).all_coeffs()]
    Delta = sp.expand(m[0] * m[2] - m[1] ** 2)
    bV = sp.expand((m[0] - m[1]) - lam * (m[1] - W * m[0]))
    bCV = sp.expand((m[0] - m[2]) / 2 - lam * (m[2] - W * m[1]))
    return dict(cubic_coeffs=cubic_coeffs, Delta=Delta, bV=bV, bCV=bCV, lam=lam)


def certificates():
    """name -> (kind, variables, polynomials)."""
    out = {}
    Pa, Pd, Pt = sp.expand(P(a)), sp.expand(P(d)), sp.expand(P(t))
    P2 = sp.expand(sp.cancel((P(f) - P(d)) / (f - d)))
    # several-node branch
    out["T1"] = ("unit", (a,), [Pa, prim(P(3 * a / 4), a)])
    out["T2"] = ("unit", (a,), [Pa, sp.expand((7 * a - 6) * (13 * a - 6))])
    D1 = Lf(X**2 * (X - d) ** 2, f)
    out["T3"] = ("unit", (d, f), [Pd, P2, prim(D1, d, f)])
    p1, p2 = X**3 * (X - d), X**2 * (X - d)
    D2 = sp.Matrix([[Lf(p1, f), Lf(p2, f)],
                    [Lf((X - d) * sp.diff(p1, X), f), Lf((X - d) * sp.diff(p2, X), f)]]).det()
    out["T4"] = ("unit", (d, f), [Pd, P2, prim(D2, d, f)])
    # one-node branch
    q = one_node()
    out["T5"] = ("divisible", (t,), [c for c in q["cubic_coeffs"] if c != 0])
    out["T6"] = ("unit", (t,), [Pt, sp.Integer(15) * t**2 - 15 * t + 4])
    out["T7"] = ("unit", (t,), [Pt, prim(q["Delta"], t)])
    out["T8"] = ("divisible", (t,), [prim(q["bV"], t), prim(q["bCV"], t)])
    out["T9"] = ("unit", (t,), [Pt, prim(q["lam"], t)])
    return out


def side_identities():
    """Exact identities quoted in Section 5 (no certificate needed)."""
    Qa = -35 * X**2 + (60 - 35 * a) * X + (60 * a - 35 * a**2 - 30)
    checks = {
        "orthogonality of P": [B(X ** (j + 1) * P(X)) for j in range(3)] == [0, 0, 0],
        "Gram determinant 1/43200": sp.Matrix(3, 3, lambda i, k: sp.Rational(1, i + k + 2)).det()
        == sp.Rational(1, 43200),
        "(X-a) Q_a = P(X) - P(a)": sp.expand((X - a) * Qa - (P(X) - P(a))) == 0,
        "int_0^a X Q_a = -(5a^2/12)(7a-6)(13a-6)": sp.expand(
            sp.integrate(X * Qa, (X, 0, a)) + sp.Rational(5, 12) * a**2 * (7 * a - 6) * (13 * a - 6)) == 0,
        "int_0^a X^2 (X-r) = a^3 (3a-4r)/12": sp.expand(
            sp.integrate(X**2 * (X - sp.Symbol("r")), (X, 0, a))
            - a**3 * (3 * a - 4 * sp.Symbol("r")) / 12) == 0,
        "P(6/7) and P(6/13) nonzero": P(sp.Rational(6, 7)) != 0 and P(sp.Rational(6, 13)) != 0,
    }
    return checks


def verify(path):
    data = json.load(open(path))
    ok = True
    for name, val in side_identities().items():
        print(f"identity {name}: {val}")
        ok = ok and bool(val)
    Pt = sp.expand(P(t))
    for name, (kind, vars_, fs) in certificates().items():
        entry = data[name]
        stored_f = [sp.sympify(s) for s in entry["polynomials"]]
        same = entry["kind"] == kind and len(stored_f) == len(fs) and all(
            sp.expand(u - v) == 0 for u, v in zip(stored_f, fs))
        if kind == "unit":
            g = [sp.sympify(s) for s in entry["cofactors"]]
            good = sp.expand(sum(gk * fk for gk, fk in zip(g, fs)) - 1) == 0
        else:
            Q = [sp.sympify(s) for s in entry["quotients"]]
            good = all(sp.expand(fk - qk * Pt) == 0 for fk, qk in zip(fs, Q))
        print(f"{name} ({kind}): polynomials match = {same}, identity holds = {good}")
        ok = ok and same and good
    print("ALL ORDER-7 CERTIFICATES VERIFIED" if ok else "SOME CERTIFICATE FAILED")
    return ok


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    sys.exit(0 if verify(os.path.join(here, "order7_certificates.json")) else 1)
