module

public import RK79.Single

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

namespace Single
variable {S : Single A b} {X T U : Fin n}

/-- The three Hankel columns for g are independent. -/
lemma extra (S : Single A b) (x t : K) :
    ∃ i, S.g i ≠ 0 ∧ c A i ≠ x ∧ c A i ≠ t := by
  by_contra! h
  have e (m : ℕ) :
      b (c A^(m+2)*S.g)-(x+t)*b (c A^(m+1)*S.g)+x*t*b (c A^m*S.g) = 0 := by
    rw [← smul_eq_mul (x+t),← smul_eq_mul (x*t),← map_smul,← map_smul,← map_sub,← map_add]
    apply (show ∀ r : V K n, r = 0 → b r = 0 from fun _ h => by rw [h,map_zero])
    ext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul,
      Pi.zero_apply,pow_add,pow_one]
    by_cases hn : S.g i = 0
    · simp [hn]
    by_cases hx : c A i = x
    · rw [hx];ring
    rw [h i hn hx];ring
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e' : b (c A * S.g) = 1/3 := by have a := S.mom 1 (by decide); norm_num at a; exact a
  norm_num [e',S.mom 0 (by decide),S.mom 1 (by decide),S.mom 2 (by decide),
    S.mom 3 (by decide),S.mom 4 (by decide),S.mass] at e0 e1 e2
  apply one_ne_zero (α:=K)
  linear_combination 180*e0-720*e1+600*e2

structure Pair (S : Single A b) (X T : Fin n) : Prop where
  xg : S.g X ≠ 0
  tg : S.g T ≠ 0
  tx : c A T ≠ c A X
  pre : Before X S.g
  early : ∀ j, j < T → S.g j ≠ 0 → c A j = c A X

lemma getPair (S : Single A b) : ∃ X T, Pair S X T := by
  obtain ⟨X,pre,xg⟩ := leading S.gn
  obtain ⟨j,hj,he,_⟩ := S.extra (c A X) 0
  obtain ⟨T,⟨tg,tx⟩,pt⟩ := first (p:=fun i => S.g i ≠ 0 ∧ c A i ≠ c A X) ⟨j,hj,he⟩
  exact ⟨X,T,xg,tg,tx,pre,fun i hi hg => Classical.byContradiction (fun hn => pt i hi ⟨hg,hn⟩)⟩

def Regular (S : Single A b) (x : K) (i : Fin n) : Prop :=
  2*x*S.err i = c A i*S.g i*(3*x-2*c A i)

lemma Pair.xn (L : Pair S X T) : c A X ≠ 0 := S.nzNode _ L.xg
lemma Pair.tn (L : Pair S X T) : c A T ≠ 0 := S.nzNode _ L.tg

lemma Pair.eq2' (L : Pair S X T) (i : Fin n) :
    A (c A*S.g) i = c A i^2*S.g i/3 - 2*c A X/3*S.err i := by
  obtain ⟨γ,h⟩ := S.eq2
  have e := h X
  rw [S.ex X _ (by intro j hj; simp [L.pre j hj]),S.errFirst L.pre] at e
  have g : γ = 2*c A X/3 := by
    apply mul_left_cancel₀ (mul_ne_zero L.xn L.xg)
    linear_combination 2*e
  rw [h,g]

lemma Pair.reg (L : Pair S X T) (hi : i ≤ T) : S.Regular (c A X) i := by
  have q : A (c A*S.g) i = A (c A X • S.g) i := S.ex.eq_at (by
    intro j hj
    by_cases hn : S.g j = 0
    · simp [hn]
    · simp [L.early j (hj.trans_le hi) hn])
  rw [L.eq2',map_smul,Pi.smul_apply,smul_eq_mul,S.eq1] at q
  unfold Regular
  linear_combination 6*q

def den (x t : K) := 3*x-2*t

lemma Pair.tValues (L : Pair S X T) :
    A (c A ^ 2*S.g) T = (c A X)^2*A S.g T ∧
    A S.err T = c A X/2*A S.g T := by
  constructor
  · have e : A (c A ^ 2*S.g) T = A ((c A X)^2 • S.g) T := S.ex.eq_at (by
      intro j hj
      by_cases hn : S.g j = 0
      · simp [hn]
      · simp [L.early j hj hn])
    rwa [map_smul,Pi.smul_apply,smul_eq_mul] at e
  · have e : A S.err T = A ((c A X/2) • S.g) T := S.ex.eq_at (by
      intro j hj
      have r := L.reg hj.le
      unfold Regular at r
      rw [Pi.smul_apply,smul_eq_mul]
      apply mul_left_cancel₀ (mul_ne_zero (show (2:K) ≠ 0 by norm_num) L.xn)
      by_cases hn : S.g j = 0
      · rw [hn] at r ⊢;linear_combination r
      · rw [L.early j hj hn] at r;linear_combination r)
    rwa [map_smul,Pi.smul_apply,smul_eq_mul] at e

lemma solveSlope {x t G Z p q : K} (tn : t ≠ 0)
    (tx : t ≠ x) (ng : G ≠ 0)
    (z : 2*x*Z = t*G*(3*x-2*t))
    (h : (p+q*t)*Z = x/2*(t*G/2-Z)) (p0 : p+q*x = 0) :
    den x t * q = x := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr tx) tn) ng)
  unfold den
  linear_combination 2*x*h - (p+q*t+x/2)*z - t*G*(3*x-2*t)*p0

lemma solveShift {x t G Z p q : K} (tn : t ≠ 0)
    (tx : t ≠ x) (ng : G ≠ 0)
    (z : 2*x*Z = t*G*(3*x-2*t))
    (h : t^3*G/4+(p+q*t)*Z = x^2*(t*G/2-Z)) (p0 : p+q*x = -x^2/2) :
    2*den x t*q = -x*(t-x) := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr tx) tn) ng)
  unfold den
  linear_combination 4*x*h - 2*(p+q*t+x^2)*z - 2*t*G*(3*x-2*t)*p0

lemma Pair.slopes (L : Pair S X T) :
    let x := c A X
    let t := c A T
    den x t ≠ 0 ∧ (∀ i, den x t * A S.err i = x*(c A i-x)*S.err i) ∧
    (∀ i, den x t*(A (c A^2*S.g) i-c A i^3*S.g i/4) =
      -(den x t*x^2+x*(t-x)*(c A i-x))*S.err i/2) := by
  obtain ⟨p,q,h⟩ := S.eq4
  obtain ⟨a,l,k⟩ := S.eq3
  have z := L.reg (le_refl T)
  unfold Regular at z
  have e := h X
  rw [S.ex X S.err (by
    intro j hj
    simp [err,L.pre j hj,S.ex j S.g (fun u hu => L.pre u (hu.trans hj))]),S.errFirst L.pre] at e
  have p0 := (mul_eq_zero.mp e.symm).resolve_right
    (div_ne_zero (mul_ne_zero L.xn L.xg) (by norm_num))
  have l0 := k X
  rw [S.ex X _ (by intro j hj;simp [L.pre j hj]),S.errFirst L.pre] at l0
  have a0 : a+l*c A X = -(c A X)^2/2 := by
    apply mul_left_cancel₀ (mul_ne_zero L.xn L.xg)
    linear_combination -2*l0
  obtain ⟨e1,e2⟩ := L.tValues
  rw [k,S.eq1] at e1
  rw [h,S.eq1] at e2
  have pq := solveSlope L.tn L.tx L.tg z e2 p0
  have al := solveShift L.tn L.tx L.tg z e1 a0
  dsimp only
  refine ⟨left_ne_zero_of_mul (pq.symm ▸ L.xn),?_,?_⟩
  · intro i
    rw [h]
    linear_combination S.err i * ((c A i-c A X)*pq + den (c A X) (c A T)*p0)
  · intro i
    rw [k]
    linear_combination S.err i/2 * ((c A i-c A X)*al + 2*den (c A X) (c A T)*a0)
end Single
end RK79
