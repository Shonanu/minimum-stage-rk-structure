module

public import RK79.Scalar

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

variable {a l k : K}
def Off (A : Op K n) (i : Fin n) := y A i = 0 ∧ c A i ≠ 0

lemma secondOff (h : Low A b) (D : Data A a l k) (d : K) :
    ∃ i, Off A i ∧ c A i ≠ d := by
  by_contra! hx
  have e : c A * gap A a l k - d • gap A a l k = 0 := by
    ext i
    by_cases hi : y A i = 0
    · by_cases n : c A i = 0
      · simp [gapVal,n]
      · simp [hx i ⟨hi,n⟩]
    · simp [gapVal,D.active i hi]
  let p := a • c A^4 + (l-d*a) • c A^3 + (k-d*l) • c A^2 - (d*k) • c A
  have hw : p ∈ W A b := by
    have ww := (W A b).sub_mem (rdata h.cy).2.1 ((W A b).smul_mem d (rwle h.cy))
    have ee : p = c A * (c A * y A) - d • (c A*y A) := by
      ext i
      have ei := congrFun e i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.zero_apply,gapVal,Kval] at ei
      simp only [p,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply]
      linear_combination ei
    exact ee.symm ▸ ww
  have hh := (W A b).add_mem ((W A b).smul_mem (35:K) hw)
    ((W A b).smul_mem a (radw h.ex h.ord))
  have eq := poly3 h.ex h.ord 0 (-35*d*k+4*a) (35*(k-d*l)-30*a) (35*(l-d*a)+60*a)
    (by
      convert hh using 1
      dsimp [p,rad]
      module)
  obtain ⟨_,h1,h2,h3⟩ := eq
  have an : a ≠ 0 := by
    intro he
    have ll : l = 0 := by linear_combination h3/35 + (d-60/35)*he
    have kk : k = 0 := by linear_combination h2/35 + d*ll + 30/35*he
    obtain ⟨s,_,_,ne,_⟩ := D.witness
    simp [Kval,he,ll,kk] at ne
  obtain ⟨s,ns,ps,ne,jj⟩ := D.witness
  apply noFactor ns ps ne jj (-35/a) (35*d/a) 0
  · ring
  · field_simp; linear_combination -h1
  · field_simp; linear_combination -h2
  · field_simp; linear_combination -h3
  · field_simp
    ring

structure Two (A : Op K n) (i j : Fin n) : Prop where
  d : Off A i
  e : Off A j
  ne : c A j ≠ c A i
  lt : i < j
  pre : ∀ u, u < i → ¬ Off A u
  mid : ∀ u, u < j → Off A u → c A u = c A i

lemma twoOff (h : Low A b) (D : Data A a l k) :
    ∃ i j, Two A i j := by
  obtain ⟨s,hs,_⟩ := secondOff h D 0
  obtain ⟨i,hi,pi'⟩ := first (p:=Off A) ⟨s,hs⟩
  obtain ⟨j,⟨hj,ne⟩,pj⟩ := first (secondOff h D (c A i))
  refine ⟨i,j,hi,hj,ne,?_,pi',fun u hu he => Classical.byContradiction fun eq => pj u hu ⟨he,eq⟩⟩
  by_contra! le
  exact le.eq_or_lt.elim (fun eq => ne (congrArg _ eq)) (fun lt => pi' j lt hj)

structure Four (A : Op K n) (x v w t : Fin n) : Prop where
  nx : y A x ≠ 0
  nv : y A v ≠ 0
  nw : y A w ≠ 0
  nt : y A t ≠ 0
  vx : c A v ≠ c A x
  wx : c A w ≠ c A x
  wv : c A w ≠ c A v
  tx : c A t ≠ c A x
  tv : c A t ≠ c A v
  tw : c A t ≠ c A w

variable {x v' w t : Fin n}
lemma Four.cover (H : Four A x v' w t) (h : Low A b) (m : Multi A) (D : Data A a l k)
    (u : Fin n) (hu : y A u ≠ 0) :
    c A u = c A x ∨ c A u = c A v' ∨ c A u = c A w ∨ c A u = c A t := by
  by_contra! ne
  obtain ⟨p,f,g,ee⟩ := h.quad m (radw h.ex h.ord)
  have rel (i : Fin n) (hi : y A i ≠ 0) :
      p*k+(p*l+f*k-4)*c A i+(p*a+f*l+g*k+30)*c A i^2+
      (f*a+g*l-60)*c A i^3+(g*a+35)*c A i^4 = 0 := by
    have hi' := ee i
    rw [radVal,D.active _ hi] at hi'
    unfold Kval P at hi'
    linear_combination -hi'
  obtain ⟨h0,h1,h2,h3,h4⟩ := coeff5 H.vx H.wx H.wv H.tx H.tv H.tw ne.1 ne.2.1 ne.2.2.1 ne.2.2.2
    (rel _ H.nx) (rel _ H.nv) (rel _ H.nw) (rel _ H.nt) (rel _ hu)
  obtain ⟨s,ns,ps,ne',jj⟩ := D.witness
  exact noFactor ns ps ne' jj g f p h0 h1 h2 h3 h4

lemma Four.transfer (H : Four A x v' w t) (h : Low A b) (m : Multi A) (D : Data A a l k)
    {g : V K n} (same : ∀ i j, y A i ≠ 0 → y A j ≠ 0 → c A i = c A j → g i = g j)
    (z1 : g x = 0) (z2 : g v' = 0) (z3 : g w = 0) (z4 : g t = 0) :
    ∀ i, y A i ≠ 0 → g i = 0 := by
  intro i hi
  rcases H.cover h m D i hi with e|e|e|e
  · exact (same _ _ hi H.nx e).trans z1
  · exact (same _ _ hi H.nv e).trans z2
  · exact (same _ _ hi H.nw e).trans z3
  · exact (same _ _ hi H.nt e).trans z4
end RK79
