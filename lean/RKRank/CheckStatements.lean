import RKRank
import Lean.Util.CollectAxioms

/-! Statement check, written separately from the formalization (16 December 2026).

The four main results are restated here with every hypothesis explicit, using only RK79's
rooted-tree definitions (`Rooted`, `size`, `gamma`, `psi`) and Mathlib. Each restatement is
closed by the corresponding theorem of the formalization, so if a formal statement said
something weaker or different from what is claimed, this file would fail to compile.

Run inside `lean/RKRank`, after `lake build`:  `lake env lean CheckStatements.lean` -/

open Module Submodule

namespace StatementCheck

/-- Theorem 2 (rank bound at order 8): order ≥ 8 forces dim span{ψ(t) : |t| ≤ 7} ≥ 11. -/
theorem thmA {K : Type} [Field K] [CharZero K] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) K) (b : Fin n → K)
    (ha : ∀ i j, i ≤ j → a i j = 0)
    (hb : ∀ t : RK79.Rooted, RK79.Rooted.size t ≤ 8 →
      (∑ i, b i * RK79.Rooted.psi a.mulVecLin t i) = (RK79.Rooted.gamma t : K)⁻¹) :
    11 ≤ finrank K (span K {v | ∃ t : RK79.Rooted, RK79.Rooted.size t ≤ 7 ∧
      RK79.Rooted.psi a.mulVecLin t = v}) :=
  RK79.rooted_rank8 ha hb

/-- Stage count: order ≥ 8 needs at least 11 stages. -/
theorem stagesA {K : Type} [Field K] [CharZero K] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) K) (b : Fin n → K)
    (ha : ∀ i j, i ≤ j → a i j = 0)
    (hb : ∀ t : RK79.Rooted, RK79.Rooted.size t ≤ 8 →
      (∑ i, b i * RK79.Rooted.psi a.mulVecLin t i) = (RK79.Rooted.gamma t : K)⁻¹) :
    11 ≤ n :=
  RK79.Tableau.barrier8 ha (RK79.order8_iff_rooted.mpr hb)

/-- The 11-stage corollary (indices from 0): D(1), b₁₁ ≠ 0, c₁₁ = 1, c₂ ≠ 0. -/
theorem corA {K : Type} [Field K] [CharZero K]
    (a : Matrix (Fin 11) (Fin 11) K) (b : Fin 11 → K)
    (ha : ∀ i j, i ≤ j → a i j = 0)
    (hb : ∀ t : RK79.Rooted, RK79.Rooted.size t ≤ 8 →
      (∑ i, b i * RK79.Rooted.psi a.mulVecLin t i) = (RK79.Rooted.gamma t : K)⁻¹) :
    (∀ j, ∑ i, b i * a i j = b j * (1 - ∑ k, a j k)) ∧
    b 10 ≠ 0 ∧ (∑ j, a 10 j) = 1 ∧ (∑ j, a 1 j) ≠ 0 :=
  RK79.Tableau.eleven ha (RK79.order8_iff_rooted.mpr hb)

/-- Theorem 1 by the direct proof: order ≥ 7 forces dim span{ψ(t) : |t| ≤ 6} ≥ 9. -/
theorem thmB {K : Type} [Field K] [CharZero K] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) K) (b : Fin n → K)
    (ha : ∀ i j, i ≤ j → a i j = 0)
    (hb : ∀ t : RK79.Rooted, RK79.Rooted.size t ≤ 7 →
      (∑ i, b i * RK79.Rooted.psi a.mulVecLin t i) = (RK79.Rooted.gamma t : K)⁻¹) :
    9 ≤ finrank K (span K {v | ∃ t : RK79.Rooted, RK79.Rooted.size t ≤ 6 ∧
      RK79.Rooted.psi a.mulVecLin t = v}) :=
  RK79.Direct.rooted_rank ha hb

end StatementCheck

#print axioms StatementCheck.thmA
#print axioms StatementCheck.stagesA
#print axioms StatementCheck.corA
#print axioms StatementCheck.thmB

open Lean Elab Command in
/-- Walk every constant reachable from a root (types and bodies, through the kernel
environment) and report any of the listed names. -/
def reach (root : Name) (watch : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let kenv := env.checked.get
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let nm := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains nm then continue
    seen := seen.insert nm
    if watch.contains nm then hits := hits.push nm
    if let some ci := kenv.find? nm then
      let body : Array Name := match ci with
        | .thmInfo v => v.value.getUsedConstants
        | .defnInfo v => v.value.getUsedConstants
        | .opaqueInfo v => v.value.getUsedConstants
        | _ => #[]
      for dep in ci.type.getUsedConstants ++ body do
        unless seen.contains dep do stack := stack.push dep
  logInfo m!"{root}: {seen.size} constants reachable; watched names found: {hits}"

-- The direct order-7 proof must not pass through the old contradiction argument.
#eval reach `StatementCheck.thmB [`RK79.rooted_rank, `RK79.rank_ge_nine, `RK79.Low,
  `RK79.Single.impossible, `RK79.multiImpossible, `sorryAx]
-- The order-8 results: report which certificates and old results they reach.
#eval reach `StatementCheck.thmA [`RK79.Order8.certS1, `RK79.Order8.certS2, `RK79.Order8.certS3,
  `RK79.Order8.certM1, `RK79.Order8.certM2, `RK79.Order8.certM3, `RK79.Order8.certM4,
  `RK79.Order8.certM5, `RK79.rank_ge_nine, `RK79.Low, `sorryAx]
#eval reach `StatementCheck.corA [`RK79.rank_ge_nine, `RK79.Low, `sorryAx]
