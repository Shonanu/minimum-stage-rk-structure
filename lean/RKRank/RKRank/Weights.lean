module
public import RKRank.Functional

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

open Classical in
def delta (A : Op K n) (x : K) : V K n := fun r => if c A r = x then 1 else 0

def wt (A : Op K n) (b : Wt K n) (r : Fin n) := b (delta A (c A r))

lemma deltaCC (A : Op K n) (x : K) : CC A (delta A x) := by
  intro i j e _
  unfold delta
  split_ifs <;> grind

namespace Full
variable {a l k : K} {s t : Fin n} (h : Full A b a l k i j s t)
include h

lemma weights (cu : CC A u) (z : u 0 = 0) :
    b u = wt A b i*u i + wt A b j*u j + wt A b s*u s + wt A b t*u t := by
  let f (r : Fin n) := u r • delta A (c A r)
  have e : b (u - (f i + f j + f s + f t)) = 0 := by
    apply h.quadrature
    · intro x y e n
      simp only [f,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,cu x y e n,
        deltaCC A (c A i) x y e n,deltaCC A (c A j) x y e n,
        deltaCC A (c A s) x y e n,deltaCC A (c A t) x y e n]
    all_goals simp [f,delta,z,c0 h.ex,h.d.2.symm,h.e.2.symm,h.f.2.symm,h.g.2.symm,
      h.ne,h.ne.symm,h.fd,h.fd.symm,h.fe,h.fe.symm,h.gd,h.gd.symm,h.ge,h.ge.symm,h.gf,h.gf.symm]
  simp only [f,map_sub,map_add,map_smul,smul_eq_mul] at e
  unfold wt
  linear_combination e

lemma weightsM (cu : CC A u) (z : u 0 = 0) (zi : u i = 0) (m : ℕ) :
    b (c A^m*u) = (c A j)^m*(wt A b j*u j) + (c A s)^m*(wt A b s*u s)
      + (c A t)^m*(wt A b t*u t) := by
  rw [h.weights (u:=c A^m*u) (fun x y e n => by simp [e,cu x y e n]) (by simp [z])]
  simp only [Pi.mul_apply,Pi.pow_apply,zi]
  ring

lemma prevent (d e f : K)
    (z : ∀ r, Off A r → wt A b r ≠ 0 → c A r = d ∨ c A r = e ∨ c A r = f) :
    False := by
  let L := (1:K) • c A^4 + (-(d+e+f)) • c A^3 + (d*e+d*f+e*f) • c A^2 + (-(d*e*f)) • c A
  have val (r : Fin n) : L r = (c A r-d)*(c A r-e)*(c A r-f)*c A r := by simp [L];ring
  have mm (m : ℕ) (_ : m ≤ 3) : b (c A^m*L) = 0 := by
    have drop (r : Fin n) (off : Off A r) : wt A b r*(c A^m*L) r = 0 := by
      by_cases n : wt A b r = 0
      · simp [n]
      rcases z r off n with eq|eq|eq <;> simp [val,eq]
    rw [h.weights (fun x y e _ => by simp [val,e]) (by simp [val,c0 h.ex]),
      drop _ h.d,drop _ h.e,drop _ h.f,drop _ h.g]
    ring
  exact one_ne_zero (poly4 h.ord mm).1

lemma nonzero : wt A b j ≠ 0 ∧ wt A b s ≠ 0 ∧ wt A b t ≠ 0 := by
  have eq {x y : Fin n} (e : c A x = c A y) : wt A b x = wt A b y := by simp [wt,e]
  refine ⟨fun n => h.prevent (c A i) (c A s) (c A t) ?_,
    fun n => h.prevent (c A i) (c A j) (c A t) ?_,fun n => h.prevent (c A i) (c A j) (c A s) ?_⟩
  all_goals
    intro r off nz
    rcases h.cover r off with e|e|e|e <;> first | exact Or.inl e | exact Or.inr (Or.inl e) | exact Or.inr (Or.inr e) | exact False.elim (nz ((eq e).trans n))

lemma whank (cu : CC A u) (z : u 0 = 0) (zi : u i = 0) :
    hank A b u = (c A j-c A s)^2*(wt A b j*u j)*(wt A b s*u s) +
      (c A j-c A t)^2*(wt A b j*u j)*(wt A b t*u t) +
      (c A s-c A t)^2*(wt A b s*u s)*(wt A b t*u t) := by
  have e0 := h.weightsM cu z zi 0
  have e1 := h.weightsM cu z zi 1
  simp only [pow_zero,one_mul,pow_one] at e0 e1
  rw [hank,e0,e1,h.weightsM cu z zi 2]
  ring

lemma two (cu : CC A u) (z : u 0 = 0) (zi : u i = 0) (zj : u j = 0) :
    hank A b u = 0 ↔ u s = 0 ∨ u t = 0 := by
  rw [h.whank cu z zi]
  simp [zj,h.nonzero.2.1,h.nonzero.2.2,sub_eq_zero,h.gf.symm]
end Full
end RK79.Order8
