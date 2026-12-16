module

public import RK79.Flag
public import RK79.Catalogue
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! The barrier for a conventional Butcher tableau. Indices start at zero. -/
noncomputable section
open Module Submodule
namespace RK79.Tableau
variable {K : Type} [Field K] {n : ℕ}

abbrev Mat (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K

def Strict (a : Mat K n) : Prop := ∀ i j, i ≤ j → a i j = 0

def op (a : Mat K n) : Op K n := a.mulVecLin

def wt (b : V K n) : Wt K n where
  toFun v := ∑ j, b j * v j
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm]

lemma op_apply (a : Mat K n) (v : V K n) (i : Fin n) :
    op a v i = ∑ j, a i j * v j := rfl

lemma wt_apply (b v : V K n) : wt b v = ∑ j, b j * v j := rfl

lemma nodes (a : Mat K n) (i : Fin n) : c (op a) i = ∑ j, a i j := by
  simp [c,op_apply]

variable {a : Mat K n} {b : V K n}

lemma Strict.explicit (ha : Strict a) : Explicit (op a) := by
  intro i v h
  rw [op_apply]
  apply Finset.sum_eq_zero
  intro j _
  rcases le_or_gt i j with le|lt
  · rw [ha i j le,zero_mul]
  · rw [h j lt,mul_zero]

def order7 (a : Mat K n) (b : V K n) : Prop := Conditions85 (op a) (wt b)

def stageMatrix (a : Mat K n) : Matrix (Fin n) (Fin 37) K :=
  Matrix.of fun i j => columns (op a) 5 (Fin.cast Tree.count37.symm j) i

lemma range_cols (a : Mat K n) :
    Set.range (stageMatrix a).col = Set.range (columns (op a) 5) := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Fin.cast Tree.count37.symm i,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨Fin.cast Tree.count37 i,?_⟩
    change columns (op a) 5 (Fin.cast Tree.count37.symm (Fin.cast Tree.count37 i)) = _
    simp

lemma rank_eq (a : Mat K n) : (stageMatrix a).rank = finrank K (E (op a) 5) := by
  rw [← Matrix.finrank_span_range_col,range_cols,span_columns]

/-- Restrict a tableau to its first n stages. -/
def truncate (a : Mat K (n+1)) : Mat K n :=
  Matrix.of fun i j => a i.castSucc j.castSucc

def front (v : V K (n+1)) : V K n := fun i => v i.castSucc

variable {a' : Mat K (n+1)} {b' : V K (n+1)}

lemma Strict.truncate (ha : Strict a') : Strict (Tableau.truncate a') :=
  fun i j h => ha i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr h)

lemma front_op (ha : Strict a') (v : V K (n+1)) :
    op (truncate a') (front v) = front (op a' v) := by
  ext i
  unfold front
  rw [op_apply,op_apply,Fin.sum_univ_castSucc (n := n),ha _ _ (Fin.le_last _),zero_mul,add_zero]
  rfl

lemma front_val (ha : Strict a') (t : Tree) :
    t.val (op (truncate a')) = front (t.val (op a')) := by
  induction t with
  | leaf => rfl
  | up t ih => rw [Tree.val,Tree.val,ih,front_op ha]
  | join t u i j => rw [Tree.val,Tree.val,i,j];rfl

lemma front_wt (hz : b' (Fin.last n) = 0) (v : V K (n+1)) :
    wt (front b') (front v) = wt b' v := by
  rw [wt_apply,wt_apply,Fin.sum_univ_castSucc (n := n),hz,zero_mul,add_zero]
  rfl

lemma delete_last (ha : Strict a') (hb : order7 a' b') (hz : b' (Fin.last n) = 0) :
    order7 (truncate a') (front b') := by
  intro t ht
  rw [front_val ha,front_wt hz]
  exact hb t ht

lemma pair_equal [CharZero K] {a : Mat K 9} (ha : Strict a) (h : c (op a) 1 = 0)
    (v : V K 9) (hv : v ∈ E (op a) 5) : v 0 = v 1 := by
  have z (v : V K 9) : op a v 1 = 0 := by
    have hv' : ∀ j : Fin 9, j < 1 → v j = (v 0 • (1 : V K 9)) j := by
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

end RK79.Tableau
