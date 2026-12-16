module

public import RK79.Nodes

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

/-- A cubic with the two lower-order defects subtracted. -/
def cub (A : Op K n) (a l k p q' : K) : V K n :=
  a • c A^3 + l • c A^2 + k • c A - (p • y A + q' • (c A*y A))
def prim (A : Op K n) (a l k : K) : V K n :=
  (a/4) • c A^4 + (l/3) • c A^3 + (k/2) • c A^2

variable {a l k : K}
lemma cubVal (A : Op K n) (a l k p q' : K) (i : Fin n) :
    cub A a l k p q' i = c A i * Kval a l k (c A i) - (p+q'*c A i)*y A i := by
  simp [cub,Kval]; ring

lemma primVal (A : Op K n) (a l k : K) (i : Fin n) :
    prim A a l k i = Jval a l k (c A i) := by
  simp [prim,Jval]; ring

lemma cubW (h : Low A b) (a l k p q' : K) :
    A (cub A a l k p q') - prim A a l k ∈ W A b := by
  have r := (R A b).add_mem ((R A b).smul_mem p h.y) ((R A b).smul_mem q' h.cy)
  convert (W A b).sub_mem ((W A b).add_mem ((W A b).add_mem
    ((W A b).smul_mem a (qw h.ex h.ord)) ((W A b).smul_mem l (rwle (zr h.ex h.ord))))
      ((W A b).smul_mem k (rwle h.y))) (rdata r).2.2 using 1
  unfold cub prim q z y
  simp only [map_sub,map_add,map_smul]
  module

lemma cubInt (h : Low A b) (m : Multi A) (hi : y A i = 0) (a l k p q' : K) :
    A (cub A a l k p q') i = Jval a l k (c A i) := by
  have e := h.zero m hi (cubW h a l k p q')
  rw [Pi.sub_apply,primVal] at e
  exact sub_eq_zero.mp e

lemma cubMem (A : Op K n) (a l k p q' : K) : cub A a l k p q' ∈ E A 3 :=
  sub_mem (add_mem (add_mem (smul_mem _ _ ((hpow A 3).mem le_rfl))
    (smul_mem _ _ ((hpow A 2).mem (by decide)))) (smul_mem _ _ ((hc A).mem (by decide))))
    (add_mem (smul_mem _ _ ((hy A).mem (by decide))) (smul_mem _ _ (Eprod ((hy A).mem le_rfl))))

def Same (A : Op K n) (v : V K n) :=
  ∀ i j, y A i ≠ 0 → y A j ≠ 0 → c A i = c A j → v i = v j

lemma cubSame (D : Data A a l k) (u v w p q' : K) : Same A (cub A u v w p q') := by
  intro i j ni nj e
  rw [cubVal,cubVal,D.active i ni,D.active j nj,e]

lemma ACubSame (h : Low A b) (m : Multi A) (D : Data A a l k) (u v w p q' : K) :
    Same A (A (cub A u v w p q')) := by
  intro i j ni nj e
  obtain ⟨a',l',k',E⟩ := h.quad m (cubW h u v w p q')
  have ei := E i
  have ej := E j
  rw [Pi.sub_apply,primVal,D.active i ni,e] at ei
  rw [Pi.sub_apply,primVal,D.active j nj] at ej
  linear_combination ei - ej

lemma needInput (ha : Explicit A) (hn : A v i ≠ 0) :
    ∃ j, j < i ∧ v j ≠ 0 := by
  by_contra! e
  exact hn (ha i v e)

lemma choosePair (h : Low A b) (m : Multi A) (D : Data A a l k) (T : Two A i j) :
    ∃ x v, x < i ∧ v < i ∧ y A x ≠ 0 ∧ y A v ≠ 0 ∧ c A v ≠ c A x := by
  have hn : A (c A) i ≠ 0 := by rw [int1 T.d.1]; exact div_ne_zero (pow_ne_zero _ T.d.2) (by norm_num)
  obtain ⟨x,hx,nx⟩ := needInput h.ex hn
  have xy : y A x ≠ 0 := fun he => T.pre x hx ⟨he,nx⟩
  let p := c A x / y A x
  obtain ⟨v,hv,nv⟩ := needInput h.ex (i := i) (v := c A - p • y A) (by
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      h.zero m T.d.1 (rdata h.y).2.2,mul_zero,sub_zero]; exact hn)
  have vy : y A v ≠ 0 := by
    intro e
    have ec : c A v = 0 := by by_contra ne; exact T.pre v hv ⟨e,ne⟩
    simp [ec,e] at nv
  refine ⟨x,v,hx,hv,xy,vy,?_⟩
  intro e
  have ey : y A v = y A x := by rw [D.active _ vy,D.active _ xy,e]
  simp [e,ey,p,xy] at nv

lemma adjustTwo {x v : Fin n} (nx : y A x ≠ 0) (nv : y A v ≠ 0)
    (ne : c A v ≠ c A x) (a l k : K) : ∃ p q',
    cub A a l k p q' x = 0 ∧ cub A a l k p q' v = 0 := by
  let r := c A x*Kval a l k (c A x)/y A x
  let s := c A v*Kval a l k (c A v)/y A v
  let slope := (s-r)/(c A v-c A x)
  refine ⟨r-slope*c A x,slope,?_,?_⟩
  · rw [cubVal,sub_add_cancel]; simp [r,nx]
  · have e : r-slope*c A x+slope*c A v = s := by
      have es : slope*(c A v-c A x) = s-r := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
      linear_combination es
    rw [cubVal,e]; simp [s,nv]

end RK79
