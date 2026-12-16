module
public import RKRank.Shape
public import RKRank.CertM1

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

variable {a l k d e : K}
def phi (a l k d r : K) :=
  a/(r+5)+(l-d*a)/(r+4)+(k-d*l)/(r+3)-d*k/(r+2)

lemma noThree (kn : k ≠ 0) (dn : d ≠ 0) (jz : Jval a l k d = 0)
    (r1 : phi a l k d 1 = e * phi a l k d 0)
    (r2 : phi a l k d 2 = e * phi a l k d 1)
    (r3 : phi a l k d 3 = e * phi a l k d 2)
    (z : k*(phi a l k d 0-phi a l k d 1) + l*((phi a l k d 0-phi a l k d 2)/2)
       + a*((phi a l k d 0-phi a l k d 3)/3) = 0) : False := by
  have nz : phi a l k d 0 ≠ 0 := by
    intro q
    have p1 : phi a l k d 1 = 0 := by rw [r1,q,mul_zero]
    have p2 : phi a l k d 2 = 0 := by rw [r2,p1,mul_zero]
    have p3 : phi a l k d 3 = 0 := by rw [r3,p2,mul_zero]
    unfold phi at q p1 p2 p3
    have u := gram (a:=a) (l:=l-d*a) (k:=k-d*l) (d:=-d*k)
      (by linear_combination q) (by linear_combination p1)
      (by linear_combination p2) (by linear_combination p3)
    exact mul_ne_zero (neg_ne_zero.mpr dn) kn u.2.2.2
  have last : k*(1-e)+l*(1-e^2)/2+a*(1-e^3)/3 = 0 := by
    apply mul_right_cancel₀ nz
    linear_combination z + (k+l*e/2+a*e^2/3)*r1 + (l/2+a*e/3)*r2 + a/3*r3
  have first : 3*d^2*a + 4*d*l + 6*k = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 dn)
    unfold Jval at jz
    linear_combination 12*jz
  unfold phi at r1 r2 r3
  apply certM1 (l/k) (a/k) d e
  · apply mul_right_cancel₀ kn
    simp only [zero_mul,div_eq_mul_inv]
    field_simp
    linear_combination 60*r1
  · apply mul_right_cancel₀ kn
    field_simp
    linear_combination 420*r2
  · apply mul_right_cancel₀ kn
    field_simp
    linear_combination 840*r3
  · apply mul_right_cancel₀ kn
    field_simp
    linear_combination first
  · apply mul_right_cancel₀ kn
    field_simp
    linear_combination -6*last

lemma orthY (hb : Eight A b) (hu : u ∈ E A 5) : b (y A*u) = 0 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t,h,rfl⟩ := hv
    rw [((hy A).prod (Hom.tree (A:=A) t rfl)).eval8 hb (by omega),zero_mul,zero_div]
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add,map_add,i,j,zero_add]
  | smul x _ _ i => rw [mul_smul_comm,map_smul,i,smul_zero]

lemma gapM (hb : Eight A b) (a l k : K) (r : ℕ) (hr : r ≤ 4) :
    b (c A^r*gap A a l k) = a/(r+4:K)+l/(r+3:K)+k/(r+2:K) := by
  simp only [gap,mul_sub,mul_add,mul_smul_comm,← mul_assoc,← pow_add,← pow_succ,
    map_sub,map_add,map_smul,smul_eq_mul,ym hb (r+1) (by omega),hb.mom (r+3) (by omega),
    hb.mom (r+2) (by omega),hb.mom (r+1) (by omega)]
  push_cast
  ring

lemma phiM (hb : Eight A b) (a l k d : K) (r : ℕ) (hr : r ≤ 3 := by decide) :
    b (c A^r*nxt A d (gap A a l k)) = phi a l k d r := by
  rw [nxt,mul_sub,← mul_assoc,← pow_succ,mul_smul_comm,map_sub,map_smul,smul_eq_mul,
    gapM hb _ _ _ _ (by omega),gapM hb _ _ _ _ (by omega)]
  unfold phi
  push_cast
  ring

lemma gapMem (A : Op K n) (a l k : K) : gap A a l k ∈ E A 3 := by
  rw [gapCub];exact cubMem _ _ _ _ _ _

namespace Shape
variable (h : Shape A b a l k)
include h
lemma gate0 : gate A a l k 0 ≠ 0 := by simp [gateVal,c0 h.ex,y0 h.ex,Kval,h.kNZ]

lemma three : Rich A (fun i => gate A a l k i ≠ 0) 3 := by
  obtain ⟨i,j,hi,hj,e,_⟩ := h.win
  rw [← gateGap,Pi.mul_apply] at hi hj
  rw [Rich]
  refine ⟨0,h.gate0,?_⟩
  rw [c0 h.ex]
  exact ⟨i,⟨right_ne_zero_of_mul hi,left_ne_zero_of_mul hi⟩,
    j,⟨⟨right_ne_zero_of_mul hj,left_ne_zero_of_mul hj⟩,e⟩,trivial⟩

lemma fourSupport (cc : ∀ v ∈ E A 5, CC A v) :
    Rich A (fun i => gate A a l k i ≠ 0) 4 := by
  obtain ⟨i,j,hi,hj,ne,pre,pr⟩ := h.win
  rw [← gateGap,Pi.mul_apply] at hi hj
  have dn := left_ne_zero_of_mul hi
  have en := left_ne_zero_of_mul hj
  have yi := h.on (right_ne_zero_of_mul hi)
  have yj := h.on (right_ne_zero_of_mul hj)
  let d := c A i
  let e := c A j
  let v := nxt A d (gap A a l k)
  have mv : v ∈ E A 4 := nxtMem _ (gapMem _ _ _ _)
  have jd : Jval a l k d = 0 := (h.toThin.gapA h.multi yi a l k).symm.trans (h.ex i _ pre)
  by_contra few
  have supp (t : Fin n) (ht : gate A a l k t ≠ 0) (ht' : c A t ≠ 0)
      (hd : c A t ≠ d) : c A t = e := by
    by_contra he
    apply few
    rw [Rich]
    refine ⟨0,h.gate0,?_⟩
    rw [c0 h.ex]
    exact ⟨i,⟨right_ne_zero_of_mul hi,dn⟩,j,⟨⟨right_ne_zero_of_mul hj,en⟩,ne⟩,
      t,⟨⟨⟨ht,ht'⟩,hd⟩,he⟩,trivial⟩
  have cv : c A*v = e • v := by
    ext t
    by_cases h' : v t = 0
    · simp [h']
    have n := h'
    simp only [v,nxtVal,← gateGap,Pi.mul_apply] at n
    have eq := supp t (right_ne_zero_of_mul (right_ne_zero_of_mul n))
      (left_ne_zero_of_mul (right_ne_zero_of_mul n)) (sub_ne_zero.mp (left_ne_zero_of_mul n))
    simp [eq]
  have zero : gate A a l k*A v = 0 := by
    ext t
    by_cases ht : gate A a l k t = 0
    · simp [ht]
    have yz := h.on ht
    have tr (r : Fin n) (yr : y A r = 0) (ct : c A t = c A r) (z : A v r = 0) :
        A v t = 0 := (cc _ (Estep mv) t r ct (by simp [yr,yz])).trans z
    apply mul_eq_zero_of_right
    by_cases n : c A t = 0
    · exact tr 0 (y0 h.ex) (by rw [n,c0 h.ex]) (h.ex 0 v (by intro l hl;exact False.elim (hl.not_ge (Fin.zero_le l))))
    by_cases hd : c A t = d
    · exact tr i yi hd (h.ex i v (by intro l hl; simp [v,nxtVal,pre l hl]))
    exact tr j yj (supp _ ht n hd) (h.ex j v pr)
  have m0 : b v = phi a l k d 0 := by simpa [v] using phiM h.ord a l k d 0
  have m1 : b (c A*v) = phi a l k d 1 := by simpa [v] using phiM h.ord a l k d 1
  have m2 : b (c A^2*v) = phi a l k d 2 := by simpa [v] using phiM h.ord a l k d 2
  have m3 : b (c A^3*v) = phi a l k d 3 := by simpa [v] using phiM h.ord a l k d 3
  apply noThree (e:=e) h.kNZ dn jd
  · rw [← m1,← m0,cv,map_smul,smul_eq_mul]
  · rw [← m2,← m1,pow_succ,mul_assoc,cv,mul_smul_comm,map_smul,smul_eq_mul,pow_one,cv]
  · rw [← m3,← m2,pow_succ,mul_assoc,cv,mul_smul_comm,map_smul,smul_eq_mul]
  have z := congrArg b zero
  simp only [gate,sub_mul,add_mul,smul_mul_assoc,one_mul,map_sub,map_add,map_smul,
    smul_eq_mul,map_zero,orthY h.ord (Estep mv),h.ord.d0 (emono _ (by decide : 4 ≤ 6) mv),
    h.ord.d1 (emono _ (by decide : 4 ≤ 5) mv),h.ord.d2 mv,m0,m1,m2,m3] at z
  linear_combination z
end Shape
end RK79.Order8
