# Stage-space rank bounds for explicit Runge–Kutta methods

## Independent verification

Use Elan with Lean `leanprover/lean4:v4.37.0-rc2`. The Lake manifest pins Mathlib to `0c200c9b54fe785fbaeea52be8f47c60245788bc` and pins its transitive dependencies. The order-seven development is the sibling folder `../RK79`, an unchanged copy of `lean/` from rk79-structure (commit `ef605e6`). Run the following commands from the directory containing this README.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command is optional if the Mathlib artifacts are already available. Fetching missing dependencies requires network access. For an additional Lean kernel replay of the project modules, run `lake env leanchecker --verbose RKRank`.

[Audit.lean](Audit.lean) prints the signatures and axiom dependencies. It rejects axioms outside `propext`, `Classical.choice` and `Quot.sound` for the four public results it inspects. It also traverses the referenced RK79 declarations, checks that the direct proof uses both direct branches, and checks that the order-eight results use all eight cofactor certificates. The old rank theorem and its low-rank assumption are excluded from those proof paths.

[CheckStatements.lean](CheckStatements.lean) was written separately from the formalization. It restates the four main results with every hypothesis explicit, using only RK79's rooted-tree definitions and Mathlib, and closes each restatement with the corresponding theorem. Run it with `lake env lean CheckStatements.lean` after `lake build`.

## Statements

The entry point is [RKRank.lean](RKRank.lean). The field has characteristic zero. The only tableau hypotheses are strict lower triangularity and the indicated rooted-tree order conditions. Repeated nodes and zero weights are allowed. Order means the algebraic conditions with tree density `Rooted.gamma`. The equivalence with an analytic ODE error estimate lies outside these results.

| Lean declaration | Conclusion |
| --- | --- |
| `RK79.rooted_rank8` | Under the conditions through eight vertices, stage vectors of trees through seven vertices span a space of dimension at least 11. |
| `RK79.barrier200` | The 200 scalar conditions imply rank at least 11 for the 85-column matrix and at least 11 stages. |
| `RK79.full_eleven` | The stage space of weight at most six is the whole space for 11 stages. |
| `RK79.Tableau.eleven` | At 11 stages, \(A^\mathsf{T} b=b\odot(1-c)\), \(b_{11}\ne0\), \(c_{11}=1\), and \(c_2\ne0\). Lean indices start at zero. |
| `RK79.Direct.rooted_rank` | Under the conditions through seven vertices, stage vectors of trees through six vertices span a space of dimension at least 9, by a direct proof. |

## Proof organization

The local RK79 dependency is the supplied order-seven development. The new modules adapt its homogeneous models, pivot arguments, and exact scalar identities. The original contradiction proof remains available as `RK79.rooted_rank`.

* [Direct7](RKRank/Direct7.lean) obtains the lower bound by counting dimensions. [Multi7](RKRank/Multi7.lean) uses a delayed linear functional. In the single-node case six pivot rows are followed by three independent vectors. Neither case assumes an upper bound on the dimension of the target space.
* [Growth](RKRank/Growth.lean) and [Split8](RKRank/Split8.lean) derive the column identities, strict growth and defect-space bounds. [Catalogue8](RKRank/Catalogue8.lean) connects the recursive trees and finite matrices.
* [Pivot8](RKRank/Pivot8.lean) gives the last-pivot obstruction. [Single8](RKRank/Single8.lean) and [EndNode](RKRank/EndNode.lean) handle one defect abscissa. [Several8](RKRank/Several8.lean) closes the other case. [Classes](RKRank/Classes.lean) counts distinct nodes recursively and interpolates on the defect support.
* `CertS1`–`CertS3` and `CertM1`–`CertM5` contain the supplied rational cofactors as Lean proofs. [Scalar8](RKRank/Scalar8.lean), [Support](RKRank/Support.lean) and [Obstruction](RKRank/Obstruction.lean) derive the certificate inputs. Verification requires no external algebra system.

For the prior formalization of the order-eight stage-count bound, see David Ketcheson's [rk-stage-bounds](https://github.com/ketch/rk-stage-bounds), `RKBound.B85`, `butcher1985_holds`. The stage-count conclusion here follows from the rank theorem. This development has no dependency on that repository.
