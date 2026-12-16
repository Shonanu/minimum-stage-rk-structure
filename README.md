# Minimum-stage explicit Runge–Kutta methods of orders 7 and 8: D(1) is forced, b₂ = 0 is not

[![DOI](https://zenodo.org/badge/github/1499896304.svg)](https://doi.org/10.5281/zenodo.25309183)

**Author:** Mo Qing (independent researcher)
**Contact:** shinyouyuunanu@gmail.com
**Status:** preliminary results, December 2026. Not peer reviewed.

This repository continues [rk79-structure](https://github.com/Shonanu/rk79-structure)
([doi:10.5281/zenodo.25160936](https://doi.org/10.5281/zenodo.25160936)), which treated nine-stage methods
of order seven. It extends those results to eleven-stage methods of order eight, and adds a direct proof at
order seven. Everything new is formalized in Lean 4 or checked in exact arithmetic.

## The questions

Classical constructions of explicit Runge–Kutta methods with the fewest stages impose simplifying assumptions.
Two of them are the column condition D(1), `Σᵢ bᵢ aᵢⱼ = bⱼ (1 − cⱼ)`, and `b₂ = 0` (Butcher 1964). Whether
these assumptions are necessary at the minimum number of stages has been unclear (Zhang 2019, §3.1).

At orders 7 and 8 the minimum numbers of stages are 9 and 11; Butcher proved that fewer are impossible (1965,
1985). For both of these cases this repository answers the two questions:

- **D(1) is forced.** Every 9-stage method of order 7, and every 11-stage method of order 8, satisfies D(1).
  No assumption is made about the nodes or the weights.
- **b₂ = 0 is not forced.** At both orders there are exact rational methods with `b₂ ≠ 0`, including methods
  whose nodes are all distinct.

## Results

**Notation.** `A` is a strictly lower triangular `s × s` matrix, `b` the weight vector and `c = A·1` the nodes.
For a rooted tree `T = [T₁, …, Tₖ]`, the stage vector is `ψ(T)_i = ∏ₘ (A ψ(Tₘ))_i`, where a leaf gives the
all-ones vector. The density is `γ(T) = |T| · ∏ₘ γ(Tₘ)`. "Order `p`" means `bᵀψ(T) = 1/γ(T)` for every rooted
tree with at most `p` vertices: 85 trees for `p = 7`, and 200 for `p = 8`.

**Theorem 1 (rank bound, order 7).** For any explicit method of order seven, with any number of stages and
coefficients in any field of characteristic zero, the stage vectors `ψ(T)` of the 37 trees with at most 6
vertices span a space of dimension at least 9.

**Theorem 2 (rank bound, order 8).** For any explicit method of order eight, with any number of stages and
coefficients in any field of characteristic zero, the stage vectors `ψ(T)` of the 85 trees with at most 7
vertices span a space of dimension at least 11.

Theorem 1 is from rk79-structure, which proved it by contradiction; this repository adds a direct proof.
Theorem 2 is new.

**Corollary.** Take `(p, s) = (7, 9)` or `(8, 11)`. An explicit method of order `p` has at least `s` stages.
Every explicit `s`-stage method of order `p` satisfies

- the column condition D(1): `Σᵢ bᵢ aᵢⱼ = bⱼ (1 − cⱼ)` for every `j`;
- `c_s = 1` and `b_s ≠ 0`;
- `c₂ ≠ 0`.

No assumption is made about distinct nodes, nonzero weights, `b₂ = 0`, or reducibility.

*Why the corollary follows.*

1. Let `rⱼ = Σᵢ bᵢ aᵢⱼ − bⱼ (1 − cⱼ)`. Take a tree `T` with at most `p − 1` vertices, let `[T]` be `T` hung
   below a new root, and let `T⁺` be `T` with an extra leaf at its root. Then
   `Σⱼ rⱼ ψ(T)ⱼ = 1/γ([T]) − 1/γ(T) + 1/γ(T⁺) = 0`.
2. The stage vectors lie in `Kˢ`, so the theorems give at least 9, resp. 11, stages. With exactly that many
   stages, the vectors `ψ(T)` span all of `Kˢ`. Hence `r = 0`, which is D(1).
3. If `b_s = 0`, the last stage could be deleted. If `c₂ = 0`, stage 2 would repeat stage 1, and the two could
   be merged. Either way a method with fewer stages would have the same order, which is impossible.
4. So `b_s ≠ 0` and `c₂ ≠ 0`, and the last component of D(1), `b_s (1 − c_s) = 0`, gives `c_s = 1`.

**Earlier results within the corollary.**
- The stage bounds are Butcher's barriers (1965, 1985).
- `c_s = 1` at both orders was proved earlier, from the caterpillar conditions alone, in D. I. Ketcheson's
  project (high-order-RK-AI, FINDINGS 27 and 29).
- D(1) at order 7 is from rk79-structure. It is recorded in FINDINGS 250 of Ketcheson's project as new to that
  project.
- FINDINGS 250 also lists the order-8 rank bound, which gives D(1) at order 8, as a possible follow-up.
  Theorem 2 supplies it.
- Numerical evidence for D(1) and `c_s = 1` at the minimum stage counts is in FINDINGS 5 and 18.

### Examples with b₂ ≠ 0

[`examples/order8_b2_nonzero.json`](examples/order8_b2_nonzero.json) contains five exact rational 11-stage
tableaux of order eight with `b₂ ≠ 0`:

| Name | Nodes | Notes | max \|aᵢⱼ\| |
|---|---|---|---|
| `Moderate` | distinct | the simplest | 2.30 |
| `Distinct` | distinct | | 2.99 |
| `Increasing` | strictly increasing | symmetric (`cᵢ + c₁₂₋ᵢ = 1`, `bᵢ = b₁₂₋ᵢ`) and equal to its own reflection `J B⁻¹ Aᵀ B J` | 5627 |
| `Pair` | `c₂ = c₁₀`, `c₄ = c₅ = 2c₃` | `b₁₀ = −b₂ = 1/10` | 12.1 |
| `PairSmall` | `c₂ = c₁₀`, `c₄ = c₅ = 2c₃` | `b₁₀ = −b₂ = 1/10` | 32.4 |

- In the three tableaux with distinct nodes, the defect `y = Ac − c²/2` vanishes exactly at stages 1, 4, 8
  and 11. In `Pair` and `PairSmall` it is nonzero only at stages 2 and 10.
- All five tableaux satisfy every condition of order eight exactly and fail all 286 conditions of order nine.
- Every weight is nonzero.
- All five satisfy D(1) and have `c₁₁ = 1`, as the corollary requires.

[`examples/order7_b2_nonzero.json`](examples/order7_b2_nonzero.json) holds the three 9-stage tableaux of order
seven with `b₂ ≠ 0` from rk79-structure (`F4_example`, `F5_example`, `F6_example`), unchanged.

To check all conditions exactly (standard library only, a few seconds):

    cd examples
    python3 check_examples.py order8_b2_nonzero.json 8
    python3 check_examples.py order7_b2_nonzero.json 7

## What this repository adds to rk79-structure

- Theorem 2, which gives D(1) for every 11-stage method of order eight. The other parts of the corollary at
  order eight were known; see above.
- A direct proof of Theorem 1. Unlike the proof in rk79-structure, it never assumes the dimension is at most 8.
- Exact 11-stage methods of order eight with `b₂ ≠ 0`, including methods with distinct nodes.
- A Lean 4 formalization of Theorem 2, of the 11-stage corollary and of the direct proof of Theorem 1.

## Context

- J. C. Butcher, *On Runge–Kutta processes of high order*, J. Austral. Math. Soc. 4 (1964) 179–194,
  https://doi.org/10.1017/S1446788700023387. His 7-stage methods of order 6 are built under simplifying
  assumptions that include D(1) and `b₂ = 0`.
- J. C. Butcher, *On the attainable order of Runge–Kutta methods*, Math. Comp. 19 (1965) 408–417,
  https://doi.org/10.1090/S0025-5718-1965-0179943-X. Order 7 needs 9 stages. Lemma 12 gives `c₇ = 1` for
  7-stage methods of order 6.
- J. C. Butcher, *The non-existence of ten stage eighth order explicit Runge–Kutta methods*, BIT 25 (1985)
  521–540, https://doi.org/10.1007/BF01935372. Order 8 needs 11 stages.
- S. I. Khashin, *A symbolic-numeric approach to the solution of the Butcher equations*, Canad. Appl. Math.
  Quart. 17 (2009) 555–569. His examples include 7-stage methods of order 6 with `b₂ ≠ 0`.
- D. K. Zhang, *Discovering new Runge–Kutta methods using unstructured numerical search* (2019),
  https://doi.org/10.48550/arXiv.1911.00318, §3.1. He describes the necessity of `b₂ = 0` and `c_s = 1` as
  unclear.
- D. I. Ketcheson, [rk-stage-bounds](https://github.com/ketch/rk-stage-bounds): Lean proofs of Butcher's
  barriers from the caterpillar conditions alone, including the statements that the last node equals 1 for
  11 and 12 stages.
- D. I. Ketcheson, [high-order-RK-AI](https://github.com/ketch/high-order-RK-AI), cited at commit `235c11c`
  (16 December 2026). Its findings list, `FINDINGS.md`, contains:
  - FINDINGS 5 and 18: numerical evidence for D(1) and `c_s = 1` at the minimum stage counts;
  - FINDINGS 24: D(1) for 7-stage methods of order 6, stated for the caterpillar conditions;
  - FINDINGS 27 and 29: `c_s = 1` for 9 stages at order 7 and for 11 stages at order 8;
  - FINDINGS 250: the record of rk79-structure;
  - FINDINGS 269: the library `RKShort`, Lean proofs that order 7 needs 9 stages and order 8 needs 11.

## What is formalized

There are two Lean 4 projects. Both use Lean `v4.37.0-rc2` and Mathlib commit `0c200c9b`, with every
dependency pinned in `lake-manifest.json`.

- [`lean/RK79`](lean/RK79) is an unchanged copy of `lean/` from rk79-structure (commit `ef605e6`). It contains
  Theorem 1, proved by contradiction, and the 9-stage corollary.
- [`lean/RKRank`](lean/RKRank) contains Theorem 2, the 11-stage corollary and the direct proof of Theorem 1. It
  depends on `../RK79`. Its [README](lean/RKRank/README.md) lists the modules.

| Lean declaration | Content |
|---|---|
| `RK79.rooted_rank8` | Theorem 2 (trees as lists of subtrees) |
| `RK79.Tableau.barrier8` | an explicit tableau of order eight has at least 11 stages |
| `RK79.barrier200` | the same from the 200 scalar conditions: the `s × 85` stage matrix has rank at least 11 |
| `RK79.full_eleven` | with 11 stages, the trees with at most 7 vertices span the whole space |
| `RK79.Tableau.eleven` | the 11-stage corollary (Lean indexes stages from 0, so `b 10` is `b₁₁`) |
| `RK79.Direct.rooted_rank` | Theorem 1, direct proof |
| `RK79.order8_iff_rooted` | the list of 200 trees is equivalent to the recursive tree conditions |
| `RK79.rooted_rank`, `RK79.Tableau.nine` | from `lean/RK79`: Theorem 1 by contradiction, and the 9-stage corollary |

The following are not formalized:
- the classical equivalence between the tree conditions and the order of accuracy for ODEs;
- the example tableaux, which are checked by exact arithmetic instead;
- the order-7 certificates T1–T9 of the blueprint. They check the paper proof; the Lean proof uses identities
  already verified in `lean/RK79`.

To build, install Elan and run the following inside `lean/RKRank`. This also builds `lean/RK79`.

    lake exe cache get
    lake build
    lake env lean Audit.lean
    lake env lean CheckStatements.lean

`Audit.lean` prints the main statements, the axioms they use and a dependency audit.
`CheckStatements.lean` restates the four main results with every hypothesis explicit and closes each with the
formal theorem.

## Verification record (16 December 2026)

Details and logs are in [`verification/`](verification).

- **Build:** `lake build` completed (3,965 jobs) with no errors or warnings. There is no `sorry`, `axiom`
  declaration or `native_decide` in the sources.
- **Axioms:** every main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
- **Proof independence:** the direct proof of Theorem 1 does not use the old contradiction proof or its
  low-rank hypothesis.
- **Certificates:** the proof of Theorem 2 uses all eight polynomial certificates.
- **Statements:** `CheckStatements.lean` compiles.
- **Kernel replay:** `leanchecker` replayed all 34 modules of `lean/RKRank` through Lean's kernel.
- **Independent checker:** the main theorems and all their dependencies, 19,582 declarations including those
  from Mathlib, were exported with `lean4export`. `nanoda`, a type checker written separately in Rust, checked
  the export, with only the three axioms above allowed, and accepted every declaration.
- **Control:** the same export with one number changed was rejected.
- **Other checks:** the polynomial certificates and the example tableaux pass their scripts
  (`verification/certificates_output.txt`, `verification/examples_check_output.txt`).

## Proofs and certificates

- [`docs/blueprint.md`](docs/blueprint.md) ([PDF](docs/blueprint.pdf)) contains complete proofs of both
  theorems, written for formalization. Every polynomial step is an explicit certificate.
- [`certificates/`](certificates) holds the certificates and their checks:
  - `order8_certificates.py` checks the eight certificates of Theorem 2 (S1–S3, M1–M5);
  - `order7_certificates.py` checks the nine of the direct proof of Theorem 1 (T1–T9).

  The certificate data are in the matching `.json` files. Both checks need Python 3 with SymPy:
  `cd certificates && python3 order8_certificates.py`. `find_cofactors.py` recomputes cofactors and also
  needs `python-flint`.
- [`notes/`](notes) holds ChatGPT's original write-ups of the two proofs, as TeX and PDF.

## AI assistance and human review

This work was done with substantial help from two AI systems. This section says who did what.

- **Me (Mo Qing).** I chose the problem and the questions. Those include extending the order-seven results
  to order eight and looking for simpler examples with `b₂ ≠ 0`. I set the plan for the formalization and
  organized the cross-checking between the systems.
- **ChatGPT (OpenAI; GPT-6.3 Astra).** It proposed the proof of Theorem 2 and the direct proof of Theorem 1. It
  found the order-eight examples with `b₂ ≠ 0`. It wrote the Lean formalization in `lean/RKRank`, as it had
  written `lean/RK79` for rk79-structure.
- **Claude (Anthropic; Claude Opus 5.5).**
  - It checked both proofs line by line, and wrote the blueprint with its polynomial certificates.
  - It checked the examples in exact arithmetic.
  - It independently built and checked the formalization, as recorded above, and wrote
    `CheckStatements.lean`.
  - It searched the literature and drafted this README.

The theorems and corollaries are verified by machine. No independent human expert has reviewed the proofs.

## Layout

| Folder | Content |
|---|---|
| [`lean/RK79`](lean/RK79) | the order-seven Lean development from rk79-structure, unchanged |
| [`lean/RKRank`](lean/RKRank) | Lean proofs of Theorem 2, the 11-stage corollary and the direct proof of Theorem 1 |
| [`docs`](docs) | the proof blueprint |
| [`certificates`](certificates) | polynomial certificates and their checks |
| [`examples`](examples) | exact tableaux with `b₂ ≠ 0` and an exact checker |
| [`notes`](notes) | ChatGPT's original notes |
| [`verification`](verification) | the logs of the verification record |

## Citation and license

To cite this repository, use the metadata in [`CITATION.cff`](CITATION.cff); GitHub's "Cite this repository"
button turns it into BibTeX or APA. The order-seven results can also be cited from rk79-structure
([doi:10.5281/zenodo.25160936](https://doi.org/10.5281/zenodo.25160936)).

[`LICENSE`](LICENSE): Apache License 2.0, as in rk79-structure and Mathlib.
