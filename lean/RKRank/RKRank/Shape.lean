module
public import RKRank.Classes

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

lemma gram {a l k d : K}
    (h0 : a/5+l/4+k/3+d/2 = 0)
    (h1 : a/6+l/5+k/4+d/3 = 0)
    (h2 : a/7+l/6+k/5+d/4 = 0)
    (h3 : a/8+l/7+k/6+d/5 = 0) :
    a = 0 ∧ l = 0 ∧ k = 0 ∧ d = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -1120*h0+8400*h1-16800*h2+9800*h3
  · linear_combination 2100*h0-15120*h1+29400*h2-16800*h3
  · linear_combination -1200*h0+8100*h1-15120*h2+8400*h3
  · linear_combination 200*h0-1200*h1+2100*h2-1120*h3

lemma poly4 (hb : Eight A b) {a l k d : K}
    (h : ∀ j : ℕ, j ≤ 3 → b (c A^j*(a • c A^4+l • c A^3+k • c A^2+d • c A)) = 0) :
    a = 0 ∧ l = 0 ∧ k = 0 ∧ d = 0 := by
  have m (j : ℕ) (hj : j ≤ 3) :
      a/(j+5:K)+l/(j+4:K)+k/(j+3:K)+d/(j+2:K) = 0 := by
    have e := h j hj
    simp only [mul_add,mul_smul_comm,← pow_add,← pow_succ,map_add,map_smul,smul_eq_mul,
      hb.mom (j+4) (by omega),hb.mom (j+3) (by omega),hb.mom (j+2) (by omega),
      hb.mom (j+1) (by omega)] at e
    push_cast at e
    convert e using 1
    ring
  apply gram
  · simpa using m 0 (by decide)
  · convert m 1 (by decide) using 1; push_cast; ring
  · convert m 2 (by decide) using 1; push_cast; ring
  · convert m 3 (by decide) using 1; push_cast; ring

variable {a l k : K}

structure Shape (A : Op K n) (b : Wt K n) (a l k : K) : Prop extends Thin A b where
  multi : Multi A
  act : ∀ i, RK79.y A i ≠ 0 → RK79.y A i = Kval a l k (c A i)

lemma shape (h : Thin A b) (m : Multi A) : ∃ a l k, Shape A b a l k := by
  obtain ⟨k,l,a,e⟩ := h.quad m (yyw h.ex h.ord)
  refine ⟨a,l,k,h,m,fun i hi => ?_⟩
  have hh := mul_right_cancel₀ hi (show y A i * y A i = _ from e i)
  rw [hh]; unfold Kval; ring

def gate (A : Op K n) (a l k : K) : V K n :=
  a • c A^2 + l • c A + k • (1 : V K n) - y A

lemma gateVal (A : Op K n) (a l k : K) (i : Fin n) :
    gate A a l k i = Kval a l k (c A i) - y A i := by simp [gate,Kval]

lemma gateMem (A : Op K n) (a l k : K) : gate A a l k ∈ E A 2 :=
  sub_mem (add_mem (add_mem (smul_mem _ _ ((hpow A 2).mem le_rfl))
    (smul_mem _ _ ((hc A).mem (by decide)))) (smul_mem _ _ ((hone A).mem (by decide))))
    ((hy A).mem le_rfl)

lemma gateGap (A : Op K n) (a l k : K) : c A*gate A a l k = gap A a l k := by
  ext i; simp [gateVal,gapVal]

lemma ym (hb : Eight A b) (j : ℕ) (hj : j ≤ 5) : b (c A^j*y A) = 0 := by
  rw [((hpow A j).prod (hy A)).eval8 hb (by omega),mul_zero,zero_div]

namespace Shape
variable (h : Shape A b a l k)
include h
lemma nz : ∃ i, y A i ≠ 0 := by
  obtain ⟨i,_,hi⟩ := leading h.toThin.nz
  exact ⟨i,hi⟩

lemma ycc : CC A (y A) := by
  intro i j e z
  by_cases n : y A i = 0
  · rw [n,z.mp n]
  rw [h.act _ n,h.act _ (mt z.mpr n),e]

lemma gcc : CC A (gate A a l k) :=
  fun i j e z => by rw [gateVal,gateVal,h.ycc i j e z,e]

lemma off (hi : y A i ≠ 0) : gate A a l k i = 0 := by rw [gateVal,h.act i hi,sub_self]
lemma on (hi : gate A a l k i ≠ 0) : y A i = 0 := by by_contra nn; exact hi (h.off nn)

lemma gapOther (d : K) : ∃ i, gap A a l k i ≠ 0 ∧ c A i ≠ d := by
  by_contra! ne
  have p : a • c A^4 + (l-d*a) • c A^3 + (k-d*l) • c A^2 + (-d*k) • c A =
      c A^2*y A-d • (c A*y A) := by
    ext i
    have e : (c A i-d)*gap A a l k i = 0 := by
      by_cases n : gap A a l k i = 0
      · simp [n]
      · simp [ne i n]
    rw [gapVal] at e
    unfold Kval at e
    simp only [Pi.add_apply,Pi.smul_apply,Pi.pow_apply,Pi.sub_apply,Pi.mul_apply,smul_eq_mul]
    linear_combination e
  obtain ⟨ha,hl,hk,_⟩ := poly4 h.ord (a:=a) (l:=l-d*a) (k:=k-d*l) (d:=-d*k) (by
    intro j hj
    rw [p,mul_sub,mul_smul_comm,← mul_assoc,← mul_assoc,← pow_add,← pow_succ,map_sub,map_smul,
      ym h.ord _ (by omega),ym h.ord _ (by omega),smul_zero,sub_zero])
  simp [ha] at hl
  simp [hl] at hk
  obtain ⟨i,hi⟩ := h.nz
  exact hi ((h.act _ hi).trans (by simp [Kval,ha,hl,hk]))

lemma win : ∃ i j, gap A a l k i ≠ 0 ∧ gap A a l k j ≠ 0 ∧ c A j ≠ c A i ∧
    Before i (gap A a l k) ∧ Before j (nxt A (c A i) (gap A a l k)) := by
  obtain ⟨s,hs,_⟩ := h.gapOther 0
  obtain ⟨i,hi,pi'⟩ := first (p:=fun i => gap A a l k i ≠ 0) ⟨s,hs⟩
  obtain ⟨j,⟨hj,e⟩,pj⟩ := first (h.gapOther (c A i))
  refine ⟨i,j,hi,hj,e,fun t ht => not_not.mp (pi' t ht),fun t ht => ?_⟩
  rw [nxtVal]
  by_cases n : gap A a l k t = 0
  · simp [n]
  · have eq : c A t = c A i := by by_contra ne; exact pj t ht ⟨n,ne⟩
    simp [eq]

lemma kNZ : k ≠ 0 := by
  obtain ⟨i,_,hi,_,_,pi',_⟩ := h.win
  rw [← gateGap,Pi.mul_apply] at hi
  have ci := left_ne_zero_of_mul hi
  have yi := h.on (right_ne_zero_of_mul hi)
  intro hk
  have pw : Before i (gate A a l k) := by
    intro j hj
    have e := pi' j hj
    rw [← gateGap,Pi.mul_apply] at e
    by_cases yj : y A j = 0
    · rcases mul_eq_zero.mp e with z|z
      · simp [gateVal,Kval,hk,yj,z]
      exact z
    exact h.off yj
  have e := h.ex i _ pw
  have z := h.toThin.zero h.multi yi (rdata h.toThin.y).2.2
  simp only [gate,map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,hk,zero_mul,z,int1 yi,h.toThin.int2 h.multi yi] at e
  have f := h.ex i _ pi'
  rw [h.toThin.gapA h.multi yi] at f
  unfold Jval at f
  rw [hk] at f
  have ha : a = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 4 ci)
    linear_combination 36*f-24*c A i*e
  have hl : l = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ci)
    rw [ha] at e
    linear_combination 2*e
  simp [gateVal,Kval,ha,hl,hk,yi] at hi
end Shape
end RK79.Order8
