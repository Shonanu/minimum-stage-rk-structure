"""Find cofactors g_k with sum_k g_k * f_k == target (default 1) by exact linear algebra.

For each total degree D = Dmin, Dmin+1, ... the unknown coefficients of the g_k
(with deg g_k + deg f_k <= D) are solved for: first mod a large prime to find a
consistent pivot set, then exactly over QQ (python-flint) on a square subsystem.
Every returned certificate is re-expanded with SymPy before it is accepted.

Requires sympy and python-flint.
"""
import time

import flint
import sympy as sp


def _monos_upto(nv, D):
    out = []

    def rec(prefix, left, i):
        if i == nv - 1:
            for k in range(left + 1):
                out.append(tuple(prefix + [k]))
            return
        for k in range(left + 1):
            rec(prefix + [k], left - k, i + 1)

    rec([], D, 0)
    return out


def _solve_at_degree(gens, vars_, target, D, prime=(1 << 62) + 135):
    polys = [sp.Poly(sp.expand(g), *vars_, domain="QQ") for g in gens]
    tp = sp.Poly(sp.expand(target), *vars_, domain="QQ")
    nv = len(vars_)
    rows = _monos_upto(nv, D)
    ridx = {m: i for i, m in enumerate(rows)}
    cols, colent = [], []
    for k, Pk in enumerate(polys):
        dk = Pk.total_degree()
        if dk > D:
            continue
        terms = Pk.terms()
        for m in _monos_upto(nv, D - dk):
            ent = {}
            for mon, cf in terms:
                ent[ridx[tuple(u + v for u, v in zip(mon, m))]] = cf
            cols.append((k, m))
            colent.append(ent)
    nr, nc = len(rows), len(cols)
    rhs = [0] * nr
    for mon, cf in tp.terms():
        if mon not in ridx:
            return None
        rhs[ridx[mon]] = cf

    def modp(q):
        q = sp.Rational(q)
        return (int(q.p) % prime) * pow(int(q.q) % prime, -1, prime) % prime

    Mp = flint.nmod_mat(nr, nc + 1, prime)
    for j, ent in enumerate(colent):
        for i, cf in ent.items():
            Mp[i, j] = modp(cf)
    for i, cf in enumerate(rhs):
        if cf != 0:
            Mp[i, nc] = modp(cf)
    R, rank = Mp.rref()
    piv = []
    for i in range(rank):
        for j in range(nc + 1):
            if int(R[i, j]) != 0:
                piv.append(j)
                break
    if nc in piv:
        return None
    T = flint.nmod_mat(len(piv), nr, prime)
    for u, j in enumerate(piv):
        for i, cf in colent[j].items():
            T[u, i] = modp(cf)
    Rt, rk = T.rref()
    rsel = []
    for i in range(rk):
        for j in range(nr):
            if int(Rt[i, j]) != 0:
                rsel.append(j)
                break
    S = flint.fmpq_mat(len(piv), len(piv))
    bvec = flint.fmpq_mat(len(piv), 1)
    rpos = {ri: u for u, ri in enumerate(rsel)}
    for v, j in enumerate(piv):
        for i, cf in colent[j].items():
            if i in rpos:
                q = sp.Rational(cf)
                S[rpos[i], v] = flint.fmpq(int(q.p), int(q.q))
    for ri, u in rpos.items():
        q = sp.Rational(rhs[ri])
        bvec[u, 0] = flint.fmpq(int(q.p), int(q.q))
    sol = S.solve(bvec)
    g = [sp.Integer(0)] * len(polys)
    for v, j in enumerate(piv):
        k, m = cols[j]
        val = sol[v, 0]
        coef = sp.Rational(int(val.p), int(val.q))
        if coef != 0:
            g[k] += coef * sp.Mul(*[var**e for var, e in zip(vars_, m)])
    if sp.expand(sum(gk * sp.expand(fk) for gk, fk in zip(g, gens)) - target) != 0:
        raise RuntimeError("certificate failed exact verification")
    return g


def find_cofactors(gens, vars_, target=1, Dmin=1, Dmax=30, verbose=True):
    t0 = time.time()
    for D in range(Dmin, Dmax + 1):
        g = _solve_at_degree(gens, vars_, target, D)
        if g is not None:
            if verbose:
                terms = [len(sp.Poly(gk, *vars_).terms()) if gk != 0 else 0 for gk in g]
                print(f"  certificate at total degree {D}; cofactor terms {terms}; {time.time() - t0:.1f}s")
            return g
    raise RuntimeError(f"no certificate up to degree {Dmax}")
