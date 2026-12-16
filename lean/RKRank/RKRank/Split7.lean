module

public import RK79.Rank

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79.Direct
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

lemma splitRank (ha : Explicit A) (hb : Seven A b) :
    finrank K (W A b) + 4 ≤ finrank K (E A 4) := by
  let S := W A b
  let T := extS S 1
  let U := extS T (c A)
  let F := extS U (c A^2)
  have no1 : (1 : V K n) ∉ S := by intro h; have := (wdata h).2.1; simp at this
  have no2 : c A ∉ T := by
    intro h
    obtain ⟨a,e⟩ := ext_iff.mp h
    have := (poly3 ha hb (-a) 1 0 0 (by simpa [sub_eq_add_neg,add_comm] using e)).2.1
    exact one_ne_zero this
  have no3 : c A^2 ∉ U := by
    intro h
    obtain ⟨d,e⟩ := ext_iff.mp h
    obtain ⟨a,e⟩ := ext_iff.mp e
    exact one_ne_zero (poly3 ha hb (-a) (-d) 1 0 (by simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using e)).2.2.1
  have no4 : c A^3 ∉ F := by
    intro h
    obtain ⟨f,e⟩ := ext_iff.mp h
    obtain ⟨d,e⟩ := ext_iff.mp e
    obtain ⟨a,e⟩ := ext_iff.mp e
    exact one_ne_zero (poly3 ha hb (-a) (-d) (-f) 1 (by simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using e)).2.2.2
  have le : F ≤ E A 4 := ext_le (ext_le (ext_le wele ((hone A).mem (by decide)))
    ((hc A).mem (by decide))) ((hpow A 2).mem (by decide))
  have low := dimUp le ((hpow A 3).mem (by decide)) no4

  rw [show F = extS U (c A^2) from rfl,ext_rank no3,show U = extS T (c A) from rfl,
      ext_rank no2,show T = extS S 1 from rfl,ext_rank no1] at low
  change finrank K S + 4 ≤ finrank K (E A 4)
  omega

structure Small (A : Op K n) (b : Wt K n) : Prop where
  ex : Explicit A
  ord : Seven A b
  w : finrank K (W A b) ≤ 3

lemma Small.rbd (h : Small A b) : finrank K (R A b) ≤ 2 := rdim h.ex h.ord h.w
lemma Small.y (h : Small A b) : RK79.y A ∈ R A b := yr h.ex h.ord
lemma Small.cy (h : Small A b) : c A * RK79.y A ∈ R A b := cyr h.ex h.ord
lemma Small.nz (h : Small A b) : RK79.y A ≠ 0 := ynz h.ex h.ord

lemma Small.basis (h : Small A b) (hv : v ∈ R A b) (hn : v ∉ line (RK79.y A))
    (hu : u ∈ R A b) : ∃ a d : K, u = a • RK79.y A + d • v := by
  obtain ⟨d,hd⟩ := extract (lineLe h.y) hv hn (by rw [lineRank h.nz]; exact h.rbd) hu
  obtain ⟨a,ha⟩ := inLine.mp hd
  exact ⟨a,d,sub_eq_iff_eq_add.mp ha⟩

lemma Small.third (h : Small A b) (hv : v ∈ R A b) (hn : v ∉ line (RK79.y A))
    (hu : u ∈ W A b) : ∃ a d e : K, u = a • RK79.y A + d • v + e • (c A*v) := by
  have nn : c A*v ∉ R A b := by
    intro he
    apply notStable h.ex h.ord h.w
    intro f hf
    obtain ⟨a,d,rfl⟩ := h.basis hv hn hf
    rw [mul_add,mul_smul_comm,mul_smul_comm]
    exact add_mem (smul_mem _ _ h.cy) (smul_mem _ _ he)
  have ll := dimUp (lineLe h.y) hv hn
  rw [lineRank h.nz] at ll
  obtain ⟨e,he⟩ := extract rwle (rdata hv).2.1 nn (h.w.trans (by omega)) hu
  obtain ⟨a,d,eq⟩ := h.basis hv hn he
  exact ⟨a,d,e,sub_eq_iff_eq_add.mp eq⟩

lemma Small.quad (h : Small A b) (m : Multi A) (hu : u ∈ W A b) :
    ∃ a d e : K, ∀ i, u i = (a+d*c A i+e*c A i^2)*RK79.y A i := by
  obtain ⟨a,d,e,rfl⟩ := h.third h.cy m hu
  exact ⟨a,d,e,by intro i;simp;ring⟩

lemma Small.zero (h : Small A b) (m : Multi A) (hi : RK79.y A i = 0)
    (hu : u ∈ W A b) : u i = 0 := by
  obtain ⟨_,_,_,he⟩ := h.quad m hu
  rw [he,hi,mul_zero]

lemma Small.int2 (h : Small A b) (m : Multi A) (hi : RK79.y A i = 0) :
    A (c A ^ 2) i = c A i ^ 3 / 3 := by
  have e := h.zero m hi (rwle (zr h.ex h.ord))
  simp only [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply] at e
  linear_combination e
lemma Small.int3 (h : Small A b) (m : Multi A) (hi : RK79.y A i = 0) :
    A (c A ^ 3) i = c A i ^ 4 / 4 := by
  have e := h.zero m hi (qw h.ex h.ord)
  simp only [q,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply] at e
  linear_combination e

lemma Small.root (h : Small A b) (m : Multi A) (hi : RK79.y A i = 0)
    (ne : c A i ≠ 0) : P (c A i) = 0 := by
  have e := h.zero m hi (radw h.ex h.ord)
  rw [radVal] at e
  exact (mul_eq_zero.mp e).resolve_left ne

lemma Small.gapA (h : Small A b) (m : Multi A) (hi : RK79.y A i = 0)
    (a l k : K) : A (gap A a l k) i = Jval a l k (c A i) := by
  have hz := h.zero m hi (rdata h.cy).2.2
  simp only [gap,Jval,map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,int1 hi,h.int2 m hi,h.int3 m hi,hz]
  ring

lemma Small.data (h : Small A b) (m : Multi A) : ∃ a l k, Data A a l k := by
  obtain ⟨k,l,a,e⟩ := h.quad m (yyw h.ex h.ord)
  have act : ∀ i, RK79.y A i ≠ 0 → RK79.y A i = Kval a l k (c A i) := by
    intro i hi
    have hh := mul_right_cancel₀ hi (show RK79.y A i * RK79.y A i = _ from e i)
    rw [hh]; unfold Kval; ring
  have gn : gap A a l k ≠ 0 := by
    intro he
    have eq : a • c A^3 + l • c A^2 + k • c A = c A*RK79.y A := sub_eq_zero.mp he
    obtain ⟨_,hk,hl,ha⟩ := poly3 h.ex h.ord 0 k l a (by
      simpa [← eq,add_assoc,add_comm,add_left_comm] using
        (show a • c A^3 + l • c A^2 + k • c A ∈ W A b from eq.symm ▸ rwle h.cy))
    obtain ⟨i,_,n⟩ := leading h.nz
    exact n ((act i n).trans (by simp [Kval,hk,hl,ha]))
  obtain ⟨i,hp,hn⟩ := leading gn
  rw [gapVal] at hn
  have hi : RK79.y A i = 0 := by by_contra ne; simp [act i ne] at hn
  rw [hi,sub_zero] at hn
  have cn := left_ne_zero_of_mul hn
  exact ⟨a,l,k,act,c A i,cn,h.root m hi cn,right_ne_zero_of_mul hn,
    (h.gapA m hi a l k).symm.trans (h.ex i _ hp)⟩
end RK79.Direct
