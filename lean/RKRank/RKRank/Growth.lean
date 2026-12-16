module

public import RKRank.Split7

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}


def Eight (A : Op K n) (b : Wt K n) : Prop :=
  ∀ t : Tree, t.w ≤ 7 → b (t.val A) = (t.density : K)⁻¹

lemma Eight.seven (hb : Eight A b) : Seven A b :=
  fun t ht => hb t (by omega)

variable {k : ℕ}
lemma Hom.eval8 (h : Hom A k u r) (hb : Eight A b) (le : k ≤ 7) :
    b u = r / (k + 1 : K) := by
  induction h with
  | tree t eq =>
    rw [hb t (by omega), Tree.density, eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_inv, div_eq_mul_inv]
  | plus _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_div]
  | scale a _ ih => rw [map_smul, smul_eq_mul, ih, mul_div_assoc]

lemma Eight.mom (hb : Eight A b) (m : ℕ) (le : m ≤ 7 := by decide) :
    b (c A^m) = 1 / (m+1:K) := (hpow A m).eval8 hb le

lemma Eight.d0 (hb : Eight A b) (hu : u ∈ E A 6) : b (A u) = b u - b (c A * u) := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t,h,rfl⟩ := hv
    have ht := Hom.tree (A := A) t rfl
    rw [ht.step.eval8 hb (by omega), ht.eval8 hb (by omega), ((hc A).prod ht).eval8 hb (by omega)]
    generalize t.w = m at h ⊢
    interval_cases m <;> norm_num <;> ring
  | zero => simp
  | add _ _ _ _ i j => simp only [map_add, mul_add,i,j]; ring
  | smul a _ _ i => simp only [map_smul, mul_smul_comm, smul_eq_mul, i]; ring

lemma Eight.d1 (hb : Eight A b) (hu : u ∈ E A 5) :
    b (c A * A u) = (b u - b (c A ^ 2 * u)) / 2 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t,h,rfl⟩ := hv
    have ht := Hom.tree (A := A) t rfl
    rw [((hc A).prod ht.step).eval8 hb (by omega), ht.eval8 hb (by omega),
      ((hpow A 2).prod ht).eval8 hb (by omega)]
    generalize t.w = m at h ⊢
    interval_cases m <;> norm_num <;> ring
  | zero => simp
  | add _ _ _ _ i j => simp only [map_add, mul_add,i,j]; ring
  | smul a _ _ i => simp only [map_smul, mul_smul_comm, smul_eq_mul, i]; ring

lemma Eight.d2 (hb : Eight A b) (hu : u ∈ E A 4) :
    b (c A ^ 2 * A u) = (b u - b (c A ^ 3 * u)) / 3 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t,h,rfl⟩ := hv
    have ht := Hom.tree (A := A) t rfl
    rw [((hpow A 2).prod ht.step).eval8 hb (by omega), ht.eval8 hb (by omega),
      ((hpow A 3).prod ht).eval8 hb (by omega)]
    generalize t.w = m at h ⊢
    interval_cases m <;> norm_num <;> ring
  | zero => simp
  | add _ _ _ _ i j => simp only [map_add, mul_add,i,j]; ring
  | smul a _ _ i => simp only [map_smul, mul_smul_comm, smul_eq_mul, i]; ring

lemma strict8 (ha : Explicit A) (hb : Eight A b) : E A 5 ≠ E A 6 := by
  intro eq
  have cs : ∀ v ∈ E A 5, c A * v ∈ E A 5 :=
    fun _ h => eq.symm ▸ Eprod h
  have as' : ∀ v ∈ E A 5, A v ∈ E A 5 :=
    fun _ h => eq.symm ▸ Estep h
  let l : Wt K n := { toFun := fun v => b v - b (c A * v)
                      map_add' := by intros; simp [mul_add]; ring
                      map_smul' := by intros; simp; ring }
  have ll (v : V K n) : l v = b v - b (c A * v) := rfl
  have h : l 1 ≠ 0 := by rw [ll, mul_one,hb.seven.one,hb.seven.c1]; norm_num
  obtain ⟨k,hk,hk'⟩ := leading (show (1 : V K n) ≠ 0 by intro e; rw [e,map_zero] at h; contradiction)
  obtain ⟨i,⟨u,hu,hp,hn⟩,mx⟩ :=
    lastIdx (p := fun j => ∃ v ∈ E A 5, Before j v ∧ l v ≠ 0)
      ⟨k,1,(hone A).mem (by decide),hk,h⟩
  have elim (v : V K n) (hv : v ∈ E A 5) (e : Before i v) (ei : v i = 0) : l v = 0 := by
    by_contra hne
    obtain ⟨j,hj,hj'⟩ := leading (show v ≠ 0 by intro en; rw [en,map_zero] at hne; contradiction)
    exact mx j (lt_of_not_ge (fun le => hj' (le.eq_or_lt.elim (fun H => H.symm ▸ ei) (e j))))
      ⟨v,hv,hj,hne⟩
  have au := elim (A u) (as' _ hu) (fun j hj => ha j u (fun k hkj => hp k (hkj.trans hj))) (ha i u hp)
  have cu := elim (c A*u-c A i • u) ((E A 5).sub_mem (cs _ hu) ((E A 5).smul_mem _ hu))
    (by intro j hj; simp [hp j hj]) (by simp)
  rw [map_sub,map_smul,smul_eq_mul] at cu
  have he : l u - l (c A * u) = 0 := by
    rw [ll,ll,mul_left_comm,← mul_assoc,← sq]
    rw [ll,hb.d0 (eq ▸ hu),hb.d1 hu] at au
    linear_combination 2*au
  have ci : c A i = 1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (c A i-1)*l u = 0 by linear_combination -cu - he)).resolve_right hn
  obtain ⟨w,hw,hw'⟩ := fibre cs hu 1
  have cw : c A*w = w := by
    ext j
    by_cases h' : c A j = 1
    · simp [h']
    · simp [(hw' j).2 h']
  have eq' := elim (u-w) ((E A 5).sub_mem hu hw) (by
    intro j hj
    by_cases h' : c A j = 1
    · simp [(hw' j).1 h']
    · simp [hp j hj,(hw' j).2 h']) (by simp [(hw' i).1 ci])
  rw [map_sub,ll w,cw,sub_self,sub_zero] at eq'
  contradiction
end RK79
