module

public import RK79.Rooted
public import RK79.Tableau

/-! Main results in the classical bracket notation and in finite matrix form. -/
@[expose] public section
open Module Submodule
namespace RK79
open Tableau
variable {K : Type} [Field K] {n : ℕ} {a : Matrix (Fin n) (Fin n) K} {b : Fin n → K}

/-- The usual rooted-tree conditions and the finite list describe the same hypotheses. -/
theorem order7_iff_rooted :
    order7 a b ↔ ∀ t : Rooted, t.size ≤ 7 →
      (∑ i, b i * t.psi a.mulVecLin i) = (t.gamma : K)⁻¹ :=
  conditions_iff.trans seven_iff_rooted

variable [CharZero K]

/-- For an explicit tableau of order at least seven, the stage vectors for trees
of order at most six span a space of dimension at least nine. -/
theorem rooted_rank
    (ha : ∀ i j, i ≤ j → a i j = 0)
    (hb : ∀ t : Rooted, t.size ≤ 7 → (∑ i, b i * t.psi a.mulVecLin i) = (t.gamma : K)⁻¹) :
    9 ≤ finrank K (span K {v | ∃ t : Rooted, t.size ≤ 6 ∧ t.psi a.mulVecLin = v}) := by
  rw [← E_eq_rooted a.mulVecLin 5]
  exact rank_ge_nine (Strict.explicit ha) (conditions_iff.mp (order7_iff_rooted.mpr hb))

/-- A scalar version with exactly 85 equations and an n-by-37 matrix. -/
theorem barrier85
    (ha : ∀ i j, i ≤ j → a i j = 0)
    (hb : ∀ j : Fin 85, (∑ i, b i * (tree85 j).val a.mulVecLin i) =
        ((tree85 j).density : K)⁻¹) :
    9 ≤ (stageMatrix a).rank ∧ 9 ≤ n :=
  ⟨rank37 ha (order7_iff.mpr hb),barrier ha (order7_iff.mpr hb)⟩

end RK79
