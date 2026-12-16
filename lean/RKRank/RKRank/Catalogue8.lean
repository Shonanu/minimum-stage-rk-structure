module

public import RK79.Rooted
public import RK79.Concrete
public import RKRank.Growth

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] {n : ℕ}



open Rooted RK79.Tree

set_option maxRecDepth 32000 in
set_option maxHeartbeats 50000000 in
theorem Tree.count200 : (catalogue 7).length = 200 := by decide +kernel

theorem eight_iff_rooted {A : Op K n} {b : Wt K n} :
    Eight A b ↔ ∀ t : Rooted, t.size ≤ 8 → b (t.psi A) = (t.gamma : K)⁻¹ := by
  constructor
  · intro h t ht
    obtain ⟨e,rfl⟩ := all_brackets t
    obtain ⟨s,g,p⟩ := e.correspondence A
    rw [p,g];exact h e (by omega)
  · intro h t ht
    obtain ⟨s,g,p⟩ := t.correspondence A
    rw [← p,← g];exact h _ (by omega)

def Conditions200 (A : Op K n) (b : Wt K n) : Prop :=
  ∀ t ∈ catalogue 7, b (t.val A) = (t.density : K)⁻¹

theorem conditions8_iff {A : Op K n} {b : Wt K n} : Conditions200 A b ↔ Eight A b := by
  constructor
  · intro h t ht
    obtain ⟨u,hu,du,vu⟩ := complete A t ht
    rw [← du,← vu]; exact h u hu
  · exact fun h t ht => h t (bound ht)

namespace Tableau
variable {a : Mat K n} {b : V K n}
def order8 (a : Mat K n) (b : V K n) : Prop := Conditions200 (op a) (wt b)

def stageMatrix85 (a : Mat K n) : Matrix (Fin n) (Fin 85) K :=
  Matrix.of fun i j => columns (op a) 6 (Fin.cast Tree.count85.symm j) i

lemma range_cols85 (a : Mat K n) :
    Set.range (stageMatrix85 a).col = Set.range (columns (op a) 6) := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Fin.cast Tree.count85.symm i,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨Fin.cast Tree.count85 i,?_⟩
    change columns (op a) 6 (Fin.cast Tree.count85.symm (Fin.cast Tree.count85 i)) = _
    simp

lemma rank_eq85 (a : Mat K n) : (stageMatrix85 a).rank = finrank K (E (op a) 6) := by
  rw [← Matrix.finrank_span_range_col,range_cols85,span_columns]

variable {a' : Mat K (n+1)} {b' : V K (n+1)}
lemma delete_last8 (ha : Strict a') (hb : order8 a' b') (hz : b' (Fin.last n) = 0) :
    order8 (truncate a') (front b') := by
  intro t ht
  rw [front_val ha,front_wt hz]
  exact hb t ht

lemma pair_equal11 [CharZero K] {a : Mat K 11} (ha : Strict a) (h : c (op a) 1 = 0)
    (v : V K 11) (hv : v ∈ E (op a) 6) : v 0 = v 1 := by
  have z (v : V K 11) : op a v 1 = 0 := by
    have hv' : ∀ j : Fin 11, j < 1 → v j = (v 0 • (1 : V K 11)) j := by
      intro j hj
      have e : j = 0 := by omega
      simp [e]
    rw [ha.explicit.eq_at hv',map_smul,Pi.smul_apply,smul_eq_mul]
    change v 0 * c (op a) 1 = _
    rw [h,mul_zero]
  have tree (t : Tree) : t.val (op a) 0 = t.val (op a) 1 := by
    induction t with
    | leaf => rfl
    | up t =>
      rw [Tree.val,z]
      exact ha.explicit 0 _ (by intro j hj; omega)
    | join t u i j => simp [Tree.val,i,j]
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t,_,rfl⟩ := hv
    exact tree t
  | zero => rfl
  | add _ _ _ _ i j => simp [i,j]
  | smul _ _ _ i => simp [i]

def tree200 (i : Fin 200) : Tree := (Tree.catalogue 7).get (Fin.cast Tree.count200.symm i)

/-- Indexed scalar formulation of the hypothesis, using only the entries of a and b. -/
theorem order8_iff : order8 a b ↔ ∀ j : Fin 200,
    (∑ i, b i * (tree200 j).val (op a) i) = ((tree200 j).density : K)⁻¹ := by
  constructor
  · exact fun h j => h _ (List.get_mem _ _)
  · intro h t ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    have e : tree200 (Fin.cast Tree.count200 i) = (Tree.catalogue 7).get i := by
      unfold tree200
      simp
    rw [wt_apply,← e]
    exact h _

end Tableau
end RK79
