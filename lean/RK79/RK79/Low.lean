module

public import RK79.Stable

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]
structure Low (A : Op K n) (b : Wt K n) : Prop where
  ex : Explicit A
  ord : Seven A b
  bd : finrank K (E A 5) ≤ 8

lemma Low.w (h : Low A b) : finrank K (W A b) ≤ 3 := wdim h.ex h.ord h.bd
lemma Low.rbd (h : Low A b) : finrank K (R A b) ≤ 2 := rdim h.ex h.ord h.w
lemma Low.y (h : Low A b) : RK79.y A ∈ R A b := yr h.ex h.ord
lemma Low.cy (h : Low A b) : c A * RK79.y A ∈ R A b := cyr h.ex h.ord
lemma Low.nz (h : Low A b) : RK79.y A ≠ 0 := ynz h.ex h.ord

def line (v : V K n) := (K ∙ v : Space K n)
lemma inLine : u ∈ line v ↔ ∃ a : K, u = a • v := by
  simp [line, Submodule.mem_span_singleton, eq_comm]
lemma lineRank (h : v ≠ 0) : finrank K (line v) = 1 := by
  have hh : v ∉ (⊥ : Space K n) := by simpa using h
  have e : extS (⊥ : Space K n) v = line v := sup_eq_right.mpr bot_le
  rw [← e,ext_rank hh,Submodule.finrank_eq_zero.mpr rfl]
lemma lineLe {S : Space K n} (h : v ∈ S) : line v ≤ S :=
  span_le.mpr (by rintro x (rfl : x = v); exact h)

lemma Low.basis (h : Low A b) (hv : v ∈ R A b) (hn : v ∉ line (RK79.y A))
    (hu : u ∈ R A b) : ∃ a d : K, u = a • RK79.y A + d • v := by
  obtain ⟨d,hd⟩ := extract (lineLe h.y) hv hn (by rw [lineRank h.nz]; exact h.rbd) hu
  obtain ⟨a,ha⟩ := inLine.mp hd
  exact ⟨a,d,sub_eq_iff_eq_add.mp ha⟩

lemma Low.third (h : Low A b) (hv : v ∈ R A b) (hn : v ∉ line (RK79.y A))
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

def Multi (A : Op K n) := c A * y A ∉ line (y A)
lemma Low.quad (h : Low A b) (m : Multi A) (hu : u ∈ W A b) :
    ∃ a d e : K, ∀ i, u i = (a+d*c A i+e*c A i^2)*RK79.y A i := by
  obtain ⟨a,d,e,rfl⟩ := h.third h.cy m hu
  exact ⟨a,d,e,by intro i;simp;ring⟩

lemma Low.zero (h : Low A b) (m : Multi A) (hi : RK79.y A i = 0)
    (hu : u ∈ W A b) : u i = 0 := by
  obtain ⟨_,_,_,he⟩ := h.quad m hu
  rw [he,hi,mul_zero]

lemma int1 (hi : RK79.y A i = 0) :
    A (c A) i = c A i ^ 2 / 2 := by
  simp only [RK79.y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply] at hi
  linear_combination hi
lemma Low.int2 (h : Low A b) (m : Multi A) (hi : RK79.y A i = 0) :
    A (c A ^ 2) i = c A i ^ 3 / 3 := by
  have e := h.zero m hi (rwle (zr h.ex h.ord))
  simp only [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply] at e
  linear_combination e
lemma Low.int3 (h : Low A b) (m : Multi A) (hi : RK79.y A i = 0) :
    A (c A ^ 3) i = c A i ^ 4 / 4 := by
  have e := h.zero m hi (qw h.ex h.ord)
  simp only [q,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply] at e
  linear_combination e

lemma Low.root (h : Low A b) (m : Multi A) (hi : RK79.y A i = 0)
    (ne : c A i ≠ 0) : P (c A i) = 0 := by
  have e := h.zero m hi (radw h.ex h.ord)
  rw [radVal] at e
  exact (mul_eq_zero.mp e).resolve_left ne

def Kval (a l k x : K) := a*x^2+l*x+k
def Jval (a l k x : K) := a*x^4/4+l*x^3/3+k*x^2/2

def gap (A : Op K n) (a l k : K) : V K n :=
  a • c A^3 + l • c A^2 + k • c A - c A * RK79.y A

lemma gapVal (A : Op K n) (a l k : K) (i : Fin n) :
    gap A a l k i = c A i * (Kval a l k (c A i)-y A i) := by
  simp [gap,Kval]; ring

lemma Low.gapA (h : Low A b) (m : Multi A) (hi : RK79.y A i = 0)
    (a l k : K) : A (gap A a l k) i = Jval a l k (c A i) := by
  have hz := h.zero m hi (rdata h.cy).2.2
  simp only [gap,Jval,map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,int1 hi,h.int2 m hi,h.int3 m hi,hz]
  ring

structure Data (A : Op K n) (a l k : K) : Prop where
  active : ∀ i, y A i ≠ 0 → y A i = Kval a l k (c A i)
  witness : ∃ s : K, s ≠ 0 ∧ P s = 0 ∧ Kval a l k s ≠ 0 ∧ Jval a l k s = 0

lemma Low.data (h : Low A b) (m : Multi A) : ∃ a l k, Data A a l k := by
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
end RK79
