#!/usr/bin/env python3
"""Exact check of the Runge-Kutta order conditions for the example tableaux.

Usage:  python3 check_examples.py FILE ORDER
        python3 check_examples.py order7_b2_nonzero.json 7
        python3 check_examples.py order8_b2_nonzero.json 8

Standard library only. All arithmetic is exact (fractions.Fraction).

For each tableau the script checks that A is strictly lower triangular and that the listed nodes
equal c = A 1. It then checks
    sum_i b_i * Phi_i(T) = 1 / gamma(T)
for every rooted tree T with at most ORDER vertices, where
    Phi(leaf) = (1, ..., 1),   Phi([T1, ..., Tk])_i = prod_m (A Phi(Tm))_i,
    gamma(T) = |T| * prod_m gamma(Tm).
It also counts the failing conditions with ORDER + 1 vertices (if any fails, the order is exactly
ORDER), and reports b_2, the last node c_s, the column condition
    D(1):  sum_i b_i a_ij = b_j (1 - c_j)  for every j,
whether the nodes are distinct, and whether every weight is nonzero.

A tableau passes if all conditions up to ORDER hold, the nodes match, some condition of order
ORDER + 1 fails, b_2 != 0, D(1) holds and c_s = 1.
"""
import json
import sys
from fractions import Fraction


def rooted_trees(max_vertices):
    """All rooted trees with 1..max_vertices vertices, grouped by size.

    A tree is the tuple of its root's subtrees, listed in a fixed canonical order,
    so each tree is generated exactly once.
    """
    by_size = {1: [()]}
    for n in range(2, max_vertices + 1):
        found = []

        def extend(remaining, smallest, children):
            if remaining == 0:
                found.append(tuple(children))
                return
            for size in range(1, remaining + 1):
                for index, subtree in enumerate(by_size[size]):
                    if (size, index) < smallest:
                        continue
                    extend(remaining - size, (size, index), children + [subtree])

        extend(n - 1, (0, 0), [])
        by_size[n] = found
    return by_size


def vertices(tree):
    return 1 + sum(vertices(t) for t in tree)


def density(tree):
    g = vertices(tree)
    for t in tree:
        g *= density(t)
    return g


def check(A, b, order, trees):
    s = len(b)
    if any(A[i][j] != 0 for i in range(s) for j in range(s) if j >= i):
        raise ValueError("A is not strictly lower triangular")
    c = [sum(A[i]) for i in range(s)]
    cache = {}

    def phi(tree):
        if tree not in cache:
            v = [Fraction(1)] * s
            for t in tree:
                w = phi(t)
                Aw = [sum(A[i][j] * w[j] for j in range(i)) for i in range(s)]
                v = [v[i] * Aw[i] for i in range(s)]
            cache[tree] = v
        return cache[tree]

    def fails(n):
        return sum(1 for tree in trees[n]
                   if sum(b[i] * x for i, x in enumerate(phi(tree))) != Fraction(1, density(tree)))

    failing_up_to_order = sum(fails(n) for n in range(1, order + 1))
    failing_next = fails(order + 1)
    d1 = all(sum(b[i] * A[i][j] for i in range(s)) == b[j] * (1 - c[j]) for j in range(s))
    return c, failing_up_to_order, failing_next, d1


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        return 2
    path, order = sys.argv[1], int(sys.argv[2])
    with open(path) as f:
        data = json.load(f)
    trees = rooted_trees(order + 1)
    n_up_to = sum(len(trees[n]) for n in range(1, order + 1))
    n_next = len(trees[order + 1])
    print(f"{path}: {len(data['tableaux'])} tableaux; {n_up_to} conditions with at most {order} vertices, "
          f"{n_next} with {order + 1} vertices")
    ok_all = True
    for tab in data["tableaux"]:
        A = [[Fraction(x) for x in row] for row in tab["A"]]
        b = [Fraction(x) for x in tab["b"]]
        s = len(b)
        c, bad, bad_next, d1 = check(A, b, order, trees)
        nodes_match = c == [Fraction(x) for x in tab["c"]]
        distinct = len(set(c)) == s
        nonzero_weights = all(x != 0 for x in b)
        ok = bad == 0 and nodes_match and bad_next > 0 and b[1] != 0 and d1 and c[-1] == 1
        ok_all &= ok
        print(f"  {tab['name']}: {s} stages; failing conditions up to order {order}: {bad}; "
              f"failing at order {order + 1}: {bad_next} of {n_next}; b2 = {b[1]}; c{s} = {c[-1]}; "
              f"D(1): {d1}; distinct nodes: {distinct}; all weights nonzero: {nonzero_weights}; "
              f"nodes match: {nodes_match} -> {'PASS' if ok else 'FAIL'}")
    print("ALL TABLEAUX PASS" if ok_all else "SOME CHECK FAILED")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
