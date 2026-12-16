module
public import RKRank.Prefix

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

/-- Three column conditions on the last three quadrature classes. -/
structure Tri (e f g x y z p q r : K) : Prop where
  a : (1-e)*x+(1-f)*y+(1-g)*z = p+q+r
  b : (1-e^2)*x+(1-f^2)*y+(1-g^2)*z = 2*(e*p+f*q+g*r)
  c : (1-e^3)*x+(1-f^3)*y+(1-g^3)*z = 3*(e^2*p+f^2*q+g^2*r)

variable {e f g x y' z' p q' r' : K}
namespace Tri
variable (tr : Tri e f g x y' z' p q' r')
include tr
lemma rotate : Tri f g e y' z' x q' r' p :=
  ⟨by linear_combination tr.a,by linear_combination tr.b,by linear_combination tr.c⟩
lemma swap : Tri e g f x z' y' p r' q' :=
  ⟨by linear_combination tr.a,by linear_combination tr.b,by linear_combination tr.c⟩

lemma two (zx : x = 0) (zp : p = 0) (zq : q' = 0) (gf : g ≠ f) :
    (1-f)*y' = 0 ∧ (1-g)*z' = 0 := by
  subst x p q'
  have m : (1-f)*y' = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr gf))
    linear_combination tr.c - (1+2*g)*tr.b + (2*g+g^2)*tr.a
  refine ⟨m,?_⟩
  by_cases n : g = 1
  · simp [n]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm n))
  linear_combination tr.b - 2*g*tr.a - (1+f-2*g)*m

lemma mono (zx : x = 0) (zy : y' = 0) (zp : p = 0) :
    (1-g)^2*(2+g-3*f)*z' = 0 := by
  subst x y' p
  linear_combination 2*tr.c-3*(f+g)*tr.b+6*f*g*tr.a

lemma allZero (zp : p = 0) (zq : q' = 0) (zr : r' = 0) (fe : f ≠ e) (ge : g ≠ e) :
    (1-e)*x = 0 := by
  subst p q' r'
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr fe) (sub_ne_zero.mpr ge))
  linear_combination tr.c-(1+f+g)*tr.b+(f+g+f*g)*tr.a

lemma exclude {d u : K} (o : Obs d u f g) (gf : g ≠ f)
    (zx : x = 0) (zp : p = 0) (nz : y' ≠ 0 ∨ z' ≠ 0)
    (dich : (y' = 0 ∨ z' = 0) ∨ (q' = 0 ∨ r' = 0)) : False := by
  have fn : 1-f ≠ 0 := sub_ne_zero.mpr (Ne.symm (fun hf => o.swap.one hf))
  have gn : 1-g ≠ 0 := sub_ne_zero.mpr (Ne.symm (fun hg => o.one hg))
  rcases dich with (m|m)|(m|m)
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 gn) (fun e => o.swap.affine e))
      (nz.resolve_left (not_not.mpr m)) (tr.mono zx m zp)
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 fn) (fun e => o.affine e))
      (nz.resolve_right (not_not.mpr m)) (tr.swap.mono zx m zp)
  · obtain ⟨a,b⟩ := tr.two zx zp m gf
    exact nz.elim (fun ny => mul_ne_zero fn ny a) (fun nz => mul_ne_zero gn nz b)
  · obtain ⟨b,a⟩ := tr.swap.two zx zp m gf.symm
    exact nz.elim (fun ny => mul_ne_zero fn ny a) (fun nz => mul_ne_zero gn nz b)
end Tri

namespace Full
variable {a l k : K} {s t : Fin n} (h : Full A b a l k i j s t)
include h

lemma tri (hv : v ∈ E A 4) (z : v 0 = 0) (zi : v i = 0) (az : A v 0 = 0) (ai : A v i = 0) :
    Tri (c A j) (c A s) (c A t) (wt A b j*v j) (wt A b s*v s) (wt A b t*v t)
      (wt A b j*A v j) (wt A b s*A v s) (wt A b t*A v t) := by
  have cv := h.cc (emono A (by decide : 4 ≤ 5) hv)
  have ca := h.cc (Estep hv)
  have m := h.weightsM cv z zi
  have n := h.weightsM ca az ai
  have a := h.ord.d0 (emono _ (by decide : 4 ≤ 6) hv)
  have b' := h.ord.d1 (emono _ (by decide : 4 ≤ 5) hv)
  have c' := h.ord.d2 hv
  have u := m 0
  have w := m 1
  have p := n 0
  have q := n 1
  simp only [pow_zero,one_mul,pow_one] at u w p q
  rw [u,w,p] at a
  rw [u,m 2,q] at b'
  rw [u,m 3,n 2] at c'
  exact ⟨by linear_combination -a,by linear_combination -2*b',by linear_combination -3*c'⟩

lemma fourImpossible (few : ¬ Rich A (early A j) 5) : False := by
  obtain ⟨v,mv,nz⟩ := h.delayedVector few
  have nv : v ≠ 0 := by intro e;simp [e] at nz
  obtain ⟨r,pr,nr⟩ := leading nv
  have lt : j < r := lt_of_not_ge (fun le => nr (through mv _ le))
  have ev := tmem mv
  have cost (m : ℕ) (hm : 5 ≤ m) : finrank K (tail A m r) + 8 ≤ finrank K (E A m) := by
    have z := shrink lt (show v ∈ tail A m j from ⟨emono A (by omega : 4 ≤ m) ev,through mv⟩) nr
    have := h.pref m hm
    omega
  have d5 := (cost 5 le_rfl).trans h.toThin.five
  have d6 := (cost 6 (by decide)).trans h.bd
  have H := lastH h.ex h.ord ev pr (by omega) (by omega)
  have z := through mv
  have az (x : Fin n) (hx : x ≤ j) := h.ex x v (fun y hy => z y (hy.le.trans hx))
  have tr := h.tri ev (z _ (Fin.zero_le _)) (z i h.lt.le) (az _ (Fin.zero_le _)) (az i h.lt.le)
  apply tr.exclude (h.obstruction few) h.gf (by rw [z j le_rfl,mul_zero]) (by rw [az j le_rfl,mul_zero])
  · exact nz.imp (mul_ne_zero h.nonzero.2.1) (mul_ne_zero h.nonzero.2.2)
  rcases mul_eq_zero.mp H with e|e
  · left
    exact ((h.two (h.cc (emono A (by decide : 4 ≤ 5) ev)) (z _ (Fin.zero_le _))
      (z i h.lt.le) (z j le_rfl)).mp e).imp (fun x => by rw [x,mul_zero]) (fun x => by rw [x,mul_zero])
  · right
    exact ((h.two (h.cc (Estep ev)) (az _ (Fin.zero_le _))
      (az i h.lt.le) (az j le_rfl)).mp e).imp (fun x => by rw [x,mul_zero]) (fun x => by rw [x,mul_zero])
end Full
end RK79.Order8
