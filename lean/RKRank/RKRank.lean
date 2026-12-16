module

public import RKRank.Catalogue8
public import RKRank.Several8
public import RKRank.Single8
public import RKRank.Direct7
public import RK79

@[expose] public section
noncomputable section
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

/-- Rank bound for all explicit methods of order at least eight. -/
theorem rank_ge_eleven {A : Op K n} {b : Wt K n} (ha : Explicit A) (hb : Eight A b) :
    11 ≤ finrank K (E A 6) := by
  have : NeZero n := ⟨by
    intro e
    have h : (1 : V K n) = 0 := by subst n; exact funext fun i => Fin.elim0 i
    have h1 := hb.seven.one
    rw [h,map_zero] at h1
    exact zero_ne_one h1⟩
  by_contra! bd
  have h : Order8.Thin A b := ⟨ha,hb,by omega⟩
  by_cases m : Multi A
  · exact Order8.severalImpossible h m
  obtain ⟨S⟩ := Order8.toSingle h m
  exact S.impossible

theorem stages_ge_eleven {m : ℕ} {A : Op K m} {b : Wt K m}
    (ha : Explicit A) (hb : Eight A b) : 11 ≤ m := by
  simpa [V,finrank_pi] using (rank_ge_eleven ha hb).trans (E A 6).finrank_le

theorem full_eleven {A : Op K 11} {b : Wt K 11} (ha : Explicit A) (hb : Eight A b) :
    E A 6 = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_le le_top
  simpa [V,finrank_pi] using rank_ge_eleven ha hb

theorem D_one8 {A : Op K 11} {b : Wt K 11} (ha : Explicit A) (hb : Eight A b)
    (v : V K 11) : b (A v) = b ((1-c A)*v) := by
  rw [sub_mul,one_mul,map_sub]
  exact hb.d0 (by rw [full_eleven ha hb];trivial)


namespace Tableau
variable {a : Mat K n} {b : V K n}

theorem rank85 (ha : Strict a) (hb : order8 a b) : 11 ≤ (stageMatrix85 a).rank := by
  rw [rank_eq85]
  exact rank_ge_eleven ha.explicit (conditions8_iff.mp hb)

theorem barrier8 (ha : Strict a) (hb : order8 a b) : 11 ≤ n :=
  stages_ge_eleven ha.explicit (conditions8_iff.mp hb)

theorem no_ten (a : Mat K 10) (b : V K 10) (ha : Strict a) : ¬ order8 a b :=
  fun hb => (by decide : ¬ 11 ≤ 10) (barrier8 ha hb)

section Eleven
variable {a : Mat K 11} {b : V K 11}

theorem D1_eleven (ha : Strict a) (hb : order8 a b) (j : Fin 11) :
    ∑ i, b i * a i j = b j * (1 - ∑ k, a j k) := by
  have h := D_one8 ha.explicit (conditions8_iff.mp hb) (fun k => if k = j then 1 else 0)
  simp [wt_apply,op_apply,nodes,mul_ite] at h
  exact h

theorem last_weight11 (ha : Strict a) (hb : order8 a b) : b 10 ≠ 0 :=
  fun hz => no_ten _ _ (Strict.truncate (n := 10) ha) (delete_last8 ha hb hz)

theorem last_node11 (ha : Strict a) (hb : order8 a b) : (∑ j, a 10 j) = 1 := by
  have h := D1_eleven ha hb 10
  have z : (∑ i, b i * a i 10) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [ha i 10 (by omega),mul_zero]
  rw [z] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (last_weight11 ha hb))).symm

theorem second_node11 (ha : Strict a) (hb : order8 a b) : (∑ j, a 1 j) ≠ 0 := by
  intro h
  have hc : c (op a) 1 = 0 := (nodes a 1).trans h
  let v : V K 11 := fun i => if i = 0 then 1 else 0
  have hv : v ∈ E (op a) 6 := by
    rw [full_eleven ha.explicit (conditions8_iff.mp hb)]
    trivial
  have e := pair_equal11 ha hc v hv
  simp [v] at e

/-- The eleven-stage consequences in the notation of the tableau, indexed from zero. -/
theorem eleven (ha : Strict a) (hb : order8 a b) :
    (∀ j, ∑ i, b i * a i j = b j * (1 - ∑ k, a j k)) ∧
    b 10 ≠ 0 ∧ (∑ j, a 10 j) = 1 ∧ (∑ j, a 1 j) ≠ 0 :=
  ⟨D1_eleven ha hb,last_weight11 ha hb,last_node11 ha hb,second_node11 ha hb⟩

end Eleven

end Tableau

open Tableau
variable {a : Matrix (Fin n) (Fin n) K} {b : Fin n → K}

omit [CharZero K] in
theorem order8_iff_rooted :
    order8 a b ↔ ∀ t : Rooted, t.size ≤ 8 →
      (∑ i, b i * t.psi a.mulVecLin i) = (t.gamma : K)⁻¹ :=
  conditions8_iff.trans eight_iff_rooted



/-- For an explicit tableau of order at least eight, the stage vectors for trees
of order at most seven span a space of dimension at least eleven. -/
theorem rooted_rank8
    (ha : ∀ i j, i ≤ j → a i j = 0)
    (hb : ∀ t : Rooted, t.size ≤ 8 → (∑ i, b i * t.psi a.mulVecLin i) = (t.gamma : K)⁻¹) :
    11 ≤ finrank K (span K {v | ∃ t : Rooted, t.size ≤ 7 ∧ t.psi a.mulVecLin = v}) := by
  rw [← E_eq_rooted a.mulVecLin 6]
  exact rank_ge_eleven (Strict.explicit ha) (conditions8_iff.mp (order8_iff_rooted.mpr hb))

/-- A scalar version with exactly 200 equations and an n-by-85 matrix. -/
theorem barrier200
    (ha : ∀ i j, i ≤ j → a i j = 0)
    (hb : ∀ j : Fin 200, (∑ i, b i * (tree200 j).val a.mulVecLin i) =
        ((tree200 j).density : K)⁻¹) :
    11 ≤ (stageMatrix85 a).rank ∧ 11 ≤ n :=
  ⟨rank85 ha (order8_iff.mpr hb),barrier8 ha (order8_iff.mpr hb)⟩

namespace Direct
theorem rooted_rank
    (ha : ∀ i j, i ≤ j → a i j = 0)
    (hb : ∀ t : Rooted, t.size ≤ 7 → (∑ i, b i * t.psi a.mulVecLin i) = (t.gamma : K)⁻¹) :
    9 ≤ finrank K (span K {v | ∃ t : Rooted, t.size ≤ 6 ∧ t.psi a.mulVecLin = v}) := by
  rw [← E_eq_rooted a.mulVecLin 5]
  exact rank_ge_nine (Strict.explicit ha) (conditions_iff.mp (order7_iff_rooted.mpr hb))

end Direct
end RK79

