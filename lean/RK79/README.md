# A rank bound for explicit Runge–Kutta methods of order seven

This Lean 4 project formalizes the general stage-space rank theorem and its nine-stage consequences from Sections 1–5 of *The Final Node, the Column Condition, and a Nonzero Second Weight*. The main results are in [RK79.lean](RK79.lean). The [proof guide](ProofGuide.md) explains the argument and the role of each module.

## Statement

Let $K$ be a field of characteristic zero, $A\in K^{s\times s}$ strictly lower triangular, $b\in K^s$, and $c=A\mathbf 1$. For a rooted tree $T=[T_1,\ldots,T_k]$, define

$$
 |T|=1+\sum_i|T_i|,\qquad
 \gamma(T)=|T|\prod_i\gamma(T_i),\qquad
 \psi_A(T)=\prod_i A\psi_A(T_i).
$$

Vector products are componentwise. A leaf has an empty list of children and an all-ones stage vector. Suppose $b^{\mathsf T}\psi_A(T)=1/\gamma(T)$ for every tree with $|T|\le7$. Then

$$
 \dim_K\mathcal E_5\ge9,\qquad
 \mathcal E_5=\operatorname{span}_K\{\psi_A(T): |T|\le6\}.
$$

It follows that $s\ge9$. For $s=9$ we have $\mathcal E_5=K^9$ and

$$
 A^{\mathsf T}b=b\odot(\mathbf1-c),\qquad b_9\ne0,\qquad c_9=1,\qquad c_2\ne0.
$$

The proof allows repeated nodes, zero weights, and reducible tableaux. It assumes neither $b_2=0$ nor $D(1)$. The input $s=0$ is allowed, although it already contradicts the first-order condition. The theorem applies over both the real and complex fields.

Order here means the algebraic rooted-tree conditions for general nonlinear problems. The equivalence with classical local truncation error for ODEs lies outside the formalization. The proof neither uses nor establishes existence of nine-stage families, the classification for $b_2\ne0$, or the other results of the elimination analysis.

## Theorems and conventions

| Declaration | Content |
| --- | --- |
| [RK79.rooted_rank](RK79.lean) | The rank bound $\dim\mathcal E_5\ge9$ with trees defined by lists of subtrees. |
| [RK79.barrier85](RK79.lean) | The 85 scalar conditions imply that the $s\times37$ stage matrix has rank at least nine and $s\ge9$. |
| [RK79.rank_ge_nine](RK79/Rank.lean) | The main theorem for linear operators on finite-dimensional spaces. |
| [RK79.Tableau.no_eight](RK79/Tableau.lean) | Exclusion of eight-stage explicit tableaux of order seven. |
| [RK79.Tableau.nine](RK79/Tableau.lean) | The four nine-stage conclusions, with each node written as a row sum. |
| [RK79.order7_iff_rooted](RK79.lean) | Equivalence of the finite list and the recursive tree conditions. |

Lean numbers `Fin s` from zero. Thus `b 8` denotes $b_9$, and row index 1 denotes the second stage. `Tableau.Strict` means $\forall i,j,\ i\le j\Rightarrow a_{ij}=0$. The operator `op` is the matrix map `mulVecLin`. [Concrete.lean](RK79/Concrete.lean) gives the entrywise sums and lemmas on explicitness, deleting the last stage, and equality of the first two stage components.

## Build and check

Use Lean `leanprover/lean4:v4.37.0-rc2` and Mathlib commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The [Lake manifest](lake-manifest.json) pins all nine dependencies. With Elan installed, run the following commands from the directory containing [lakefile.toml](lakefile.toml). The first command retrieves the Mathlib cache and can be skipped if it is already available.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker --verbose RK79
```

Run the kernel replay after the build to limit peak memory use. The reference replay used `LEAN_NUM_THREADS=2`. A value of 1 reduces concurrency. Lake uses `.lake/packages` in this directory. All nine dependency revisions were checked against the manifest, with no changes to tracked files.

## Verification evidence

- The clean build covered all 22 project modules. [Audit.lean](Audit.lean) prints four theorem signatures and runs `#print axioms` on 25 declarations. The [recorded signatures and dependencies](evidence/axioms.txt) use only subsets of `propext`, `Classical.choice`, and `Quot.sound`. The proofs use no extra axioms or compiler-based substitutes for kernel checking.
- The [source and axiom checks](evidence/mcp.json) report `standard` for both `rank_ge_nine` and `rooted_rank`. Kernel replay checked the declarations added by each module in its imported environment. This uses the same Lean kernel as compilation.
- The [tree catalogue](evidence/trees.csv) lists the zero-based index, order, density, and bracket notation. A leaf is `[]` and a root with two leaves is `[[][]]`. Run `lake env lean --run ExportTrees.lean` to print the catalogue. Comparison with an independent Python enumeration, up to permutation of children, found each of the 85 shapes exactly once with identical order and density. The proof does not read the CSV file.
