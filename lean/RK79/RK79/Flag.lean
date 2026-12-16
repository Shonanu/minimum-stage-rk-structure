module

public import RK79.Basic

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

variable {S T : Space K n} {u v : V K n} {i : Fin n} {A : Op K n} {b : Wt K n}

lemma dimUp (h : S ≤ T) (hv : v ∈ T) (hn : v ∉ S) :
    finrank K S + 1 ≤ finrank K T := by
  by_contra! e
  have := Submodule.eq_of_le_of_finrank_le h (by omega)
  exact hn (this.symm ▸ hv)

def extS (S : Space K n) (v : V K n) : Space K n := S ⊔ K ∙ v

lemma ext_iff : u ∈ extS S v ↔ ∃ a : K, u - a • v ∈ S := by
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hq
    exact ⟨a,by simpa [← he]⟩
  · rintro ⟨a,h⟩
    exact Submodule.mem_sup.mpr ⟨_,h,_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,by simp⟩

lemma ext_le (h : S ≤ T) (hv : v ∈ T) : extS S v ≤ T :=
  sup_le h (span_le.mpr (by rintro x (rfl : x = v); exact hv))

lemma ext_rank (h : v ∉ S) : finrank K (extS S v) = finrank K S + 1 :=
  Submodule.finrank_sup_span_singleton h

lemma extract (h : S ≤ T) (hv : v ∈ T) (hn : v ∉ S)
    (dim : finrank K T ≤ finrank K S + 1) (hu : u ∈ T) :
    ∃ a : K, u - a • v ∈ S := by
  have eq := Submodule.eq_of_le_of_finrank_le (ext_le h hv) (by rw [ext_rank hn]; exact dim)
  exact ext_iff.mp (eq.symm ▸ hu : u ∈ extS S v)

def Before (i : Fin n) (v : V K n) := ∀ j, j < i → v j = 0

lemma first {p : Fin n → Prop} (h : ∃ j, p j) : ∃ i, p i ∧ ∀ j, j < i → ¬ p j := by
  classical
  obtain ⟨j,hj⟩ := h
  let s := Finset.univ.filter p
  have hh : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  refine ⟨s.min' hh, (Finset.mem_filter.mp (s.min'_mem hh)).2, ?_⟩
  intro k hk hp
  exact hk.not_ge (s.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))

lemma lastIdx {p : Fin n → Prop} (h : ∃ j, p j) : ∃ i, p i ∧ ∀ j, i < j → ¬ p j := by
  classical
  obtain ⟨j,hj⟩ := h
  let s := Finset.univ.filter p
  have hh : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  refine ⟨s.max' hh, (Finset.mem_filter.mp (s.max'_mem hh)).2, ?_⟩
  intro k hk hp
  exact hk.not_ge (s.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))

lemma leading (h : v ≠ 0) : ∃ i, Before i v ∧ v i ≠ 0 := by
  obtain ⟨i,hi,hp⟩ := first (p := fun j => v j ≠ 0) (by
    by_contra! e
    exact h (funext e))
  exact ⟨i,fun j hj => not_not.mp (hp j hj),hi⟩

lemma Explicit.eq_at (ha : Explicit A) (h : ∀ j, j < i → u j = v j) :
    A u i = A v i := by
  have := ha i (u-v) (fun j hj => sub_eq_zero.mpr (h j hj))
  simpa [map_sub,sub_eq_zero] using this

/-- A pivot in the quotient, without a choice of basis. -/
lemma pivot (h : v ∉ S) :
    ∃ i w, v-w ∈ S ∧ Before i w ∧ w i ≠ 0 ∧
      ∀ r ∈ S, Before i r → r i = 0 := by
  have hh : v ≠ 0 := by rintro rfl; exact h S.zero_mem
  obtain ⟨i,hi,hi'⟩ := leading hh
  obtain ⟨k,⟨w,hw,hk,hk'⟩,mx⟩ :=
    lastIdx (p := fun j => ∃ w, v-w ∈ S ∧ Before j w ∧ w j ≠ 0)
      ⟨i,v,by simp,hi,hi'⟩
  refine ⟨k,w,hw,hk,hk',?_⟩
  intro r hr hrp
  by_contra hn
  let a := w k / r k
  have he : v-(w-a • r) ∈ S := by
    rw [← sub_add]
    exact S.add_mem hw (S.smul_mem a hr)
  have ne : w-a • r ≠ 0 := by intro e; rw [e,sub_zero] at he; contradiction
  obtain ⟨l,hl,hl'⟩ := leading ne
  apply mx l _ ⟨_,he,hl,hl'⟩
  by_contra! le
  apply hl'
  rcases le.eq_or_lt with rfl|lt
  · simp [a,hn]
  · simp [hk l lt,hrp l lt]

/-- Invariance under the diagonal operator lets us isolate a single fiber. -/
lemma fibre (stable : ∀ w ∈ S, u*w ∈ S) (hv : v ∈ S) (x : K) :
    ∃ w ∈ S, ∀ j, (u j = x → w j = v j) ∧ (u j ≠ x → w j = 0) := by
  classical
  suffices ∀ s : Finset (Fin n), ∃ w ∈ S, ∀ j,
      (u j = x → w j = v j) ∧ (j ∈ s → u j ≠ x → w j = 0) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨v,hv,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨w,hw,he⟩ := ih
    by_cases hi : u i = x
    · refine ⟨w,hw,fun j => ⟨(he j).1,?_⟩⟩
      intro hj hn
      rcases Finset.mem_insert.mp hj with rfl|hj
      · contradiction
      · exact (he j).2 hj hn
    · refine ⟨_,S.smul_mem (x-u i)⁻¹ (S.sub_mem (stable w hw) (S.smul_mem (u i) hw)),?_⟩
      intro j
      constructor
      · intro hj
        simp only [Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,smul_eq_mul,hj,(he j).1 hj]
        rw [← sub_mul, inv_mul_cancel_left₀ (sub_ne_zero.mpr (Ne.symm hi))]
      · intro hj hn
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simp
        · simp [(he j).2 hj hn]

lemma Seven.one (hb : Seven A b) : b 1 = 1 := by simpa using hb.mom 0
lemma Seven.c1 (hb : Seven A b) : b (c A) = 1/2 := by have h := hb.mom 1; norm_num at h; exact h

lemma strict (ha : Explicit A) (hb : Seven A b) : E A 4 ≠ E A 5 := by
  intro eq
  have cs : ∀ v ∈ E A 4, c A * v ∈ E A 4 :=
    fun _ h => eq.symm ▸ Eprod h
  have as' : ∀ v ∈ E A 4, A v ∈ E A 4 :=
    fun _ h => eq.symm ▸ Estep h
  let l : Wt K n := { toFun := fun v => b v - b (c A * v)
                      map_add' := by intros; simp [mul_add]; ring
                      map_smul' := by intros; simp; ring }
  have ll (v : V K n) : l v = b v - b (c A * v) := rfl
  have h : l 1 ≠ 0 := by rw [ll, mul_one,hb.one,hb.c1]; norm_num
  obtain ⟨k,hk,hk'⟩ := leading (show (1 : V K n) ≠ 0 by intro e; rw [e,map_zero] at h; contradiction)
  obtain ⟨i,⟨u,hu,hp,hn⟩,mx⟩ :=
    lastIdx (p := fun j => ∃ v ∈ E A 4, Before j v ∧ l v ≠ 0)
      ⟨k,1,(hone A).mem (by decide),hk,h⟩
  have elim (v : V K n) (hv : v ∈ E A 4) (e : Before i v) (ei : v i = 0) : l v = 0 := by
    by_contra hne
    obtain ⟨j,hj,hj'⟩ := leading (show v ≠ 0 by intro en; rw [en,map_zero] at hne; contradiction)
    exact mx j (lt_of_not_ge (fun le => hj' (le.eq_or_lt.elim (fun H => H.symm ▸ ei) (e j))))
      ⟨v,hv,hj,hne⟩
  have au := elim (A u) (as' _ hu) (fun j hj => ha j u (fun k hkj => hp k (hkj.trans hj))) (ha i u hp)
  have cu := elim (c A*u-c A i • u) ((E A 4).sub_mem (cs _ hu) ((E A 4).smul_mem _ hu))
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
  have eq' := elim (u-w) ((E A 4).sub_mem hu hw) (by
    intro j hj
    by_cases h' : c A j = 1
    · simp [(hw' j).1 h']
    · simp [hp j hj,(hw' j).2 h']) (by simp [(hw' i).1 ci])
  rw [map_sub,ll w,cw,sub_self,sub_zero] at eq'
  contradiction
end RK79
