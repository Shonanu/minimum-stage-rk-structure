module

public import RK79.Rank
public import RK79.Concrete

/-! Public results for a strictly lower triangular Butcher matrix. -/
@[expose] public section
noncomputable section
namespace RK79.Tableau
variable {K : Type} [Field K] {n : ℕ} {a : Mat K n} {b : V K n}

def tree85 (i : Fin 85) : Tree := (Tree.catalogue 6).get (Fin.cast Tree.count85.symm i)

/-- Indexed scalar formulation of the hypothesis, using only the entries of a and b. -/
theorem order7_iff : order7 a b ↔ ∀ j : Fin 85,
    (∑ i, b i * (tree85 j).val (op a) i) = ((tree85 j).density : K)⁻¹ := by
  constructor
  · exact fun h j => h _ (List.get_mem _ _)
  · intro h t ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    have e : tree85 (Fin.cast Tree.count85 i) = (Tree.catalogue 6).get i := by
      unfold tree85
      simp
    rw [wt_apply,← e]
    exact h _

variable [CharZero K]

/-- Rank of the 37-column matrix, assuming only strict triangularity and
the 85 scalar order conditions. -/
theorem rank37 (ha : Strict a) (hb : order7 a b) : 9 ≤ (stageMatrix a).rank := by
  rw [rank_eq]
  exact rank_ge_nine ha.explicit (conditions_iff.mp hb)

theorem barrier (ha : Strict a) (hb : order7 a b) : 9 ≤ n :=
  stages_ge_nine ha.explicit (conditions_iff.mp hb)

theorem no_eight (a : Mat K 8) (b : V K 8) (ha : Strict a) : ¬ order7 a b :=
  fun hb => (by decide : ¬ 9 ≤ 8) (barrier ha hb)

section Nine
variable {a : Mat K 9} {b : V K 9}

theorem D1 (ha : Strict a) (hb : order7 a b) (j : Fin 9) :
    ∑ i, b i * a i j = b j * (1 - ∑ k, a j k) := by
  have h := D_one ha.explicit (conditions_iff.mp hb) (fun k => if k = j then 1 else 0)
  simp [wt_apply,op_apply,nodes,mul_ite] at h
  exact h

theorem last_weight (ha : Strict a) (hb : order7 a b) : b 8 ≠ 0 :=
  fun hz => no_eight _ _ (Strict.truncate (n := 8) ha) (delete_last ha hb hz)

theorem last_node (ha : Strict a) (hb : order7 a b) : (∑ j, a 8 j) = 1 := by
  have h := D1 ha hb 8
  have z : (∑ i, b i * a i 8) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [ha i 8 (by omega),mul_zero]
  rw [z] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (last_weight ha hb))).symm

theorem second_node (ha : Strict a) (hb : order7 a b) : (∑ j, a 1 j) ≠ 0 := by
  intro h
  have hc : c (op a) 1 = 0 := (nodes a 1).trans h
  let v : V K 9 := fun i => if i = 0 then 1 else 0
  have hv : v ∈ E (op a) 5 := by
    rw [full_nine ha.explicit (conditions_iff.mp hb)]
    trivial
  have e := pair_equal ha hc v hv
  simp [v] at e

/-- The nine-stage consequences in the notation of the tableau, indexed from zero. -/
theorem nine (ha : Strict a) (hb : order7 a b) :
    (∀ j, ∑ i, b i * a i j = b j * (1 - ∑ k, a j k)) ∧
    b 8 ≠ 0 ∧ (∑ j, a 8 j) = 1 ∧ (∑ j, a 1 j) ≠ 0 :=
  ⟨D1 ha hb,last_weight ha hb,last_node ha hb,second_node ha hb⟩

end Nine
end RK79.Tableau
