module

public import RK79.Pair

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

structure Third (S : Single A b) (X T U : Fin n) : Prop extends Pair S X T where
  ug : S.g U ≠ 0
  ux : c A U ≠ c A X
  ut : c A U ≠ c A T
  early3 : ∀ j, j < U → S.g j ≠ 0 → c A j = c A X ∨ c A j = c A T

lemma getThird (L : Pair S X T) : ∃ U, Third S X T U := by
  obtain ⟨U,⟨a,d,e⟩,hp⟩ := first (S.extra (c A X) (c A T))
  refine ⟨U,L,a,d,e,?_⟩
  intro j hj ne
  by_contra! hn
  exact hp j hj ⟨ne,hn⟩

def branch (x t u g z : K) :=
  (x+t)*(u^2*g/3-2*x/3*z) - x*t*(u*g/2-z)

def remR (x t u g z : K) :=
  den x t * (branch x t u g z - u^3*g/4) +
  (den x t*x^2+x*(t-x)*(u-x))*z/2

def remV (x t u g z : K) :=
  den x t*(3*x/2*(u^2*g/3-2*x/3*z)-branch x t u g z)-x^2*(u-x)*z

lemma Third.expandA (H : Third S X T U) (le : i ≤ U) :
    A (c A^2*S.g) i = branch (c A X) (c A T) (c A i) (S.g i) (S.err i) := by
  have eq : A (c A^2*S.g) i = A ((c A X+c A T) • (c A*S.g) -
      (c A X*c A T) • S.g) i := by
    apply S.ex.eq_at
    intro j hj
    by_cases e : S.g j = 0
    · simp [e]
    rcases H.early3 j (hj.trans_le le) e with h|h <;> simp [h] <;> ring
  rw [eq,map_sub,map_smul,map_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,H.toPair.eq2',S.eq1]
  rfl

lemma Third.relationR (H : Third S X T U) (le : i ≤ U) :
    remR (c A X) (c A T) (c A i) (S.g i) (S.err i) = 0 := by
  unfold remR
  rw [← H.expandA le,H.toPair.slopes.2.2]
  ring

lemma Third.relationV (H : Third S X T U) (le : i ≤ U)
    (hp : ∀ j, j < i → S.Regular (c A X) j) :
    remV (c A X) (c A T) (c A i) (S.g i) (S.err i) = 0 := by
  have e : A (c A X • S.err) i =
      A ((3*c A X/2) • (c A*S.g)-c A^2*S.g) i := by
    apply S.ex.eq_at
    intro j hj
    have hj' := hp j hj
    unfold Regular at hj'
    simp only [Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul]
    linear_combination hj'/2
  rw [map_smul,map_sub,map_smul,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,H.toPair.eq2',H.expandA le] at e
  unfold remV
  rw [← e, mul_left_comm, H.toPair.slopes.2.1]
  ring

lemma forcesRegular {x t u g z : K} (nd : den x t ≠ 0) (nt : u ≠ t)
    (hr : remR x t u g z = 0) (hv : remV x t u g z = 0) :
    2*x*z = u*g*(3*x-2*u) := by
  apply mul_left_cancel₀ (mul_ne_zero nd (sub_ne_zero.mpr (Ne.symm nt)))
  unfold remR remV branch den at *
  linear_combination 8*hr + 2*hv

lemma Third.abnormal (H : Third S X T U) : ¬ S.Regular (c A X) U := by
  intro h
  have r := H.relationR (le_refl U)
  have nz := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero H.ug
    (S.nzNode U H.ug)) H.toPair.xn) (sub_ne_zero.mpr H.ut.symm)) (sub_ne_zero.mpr H.ux.symm)
  apply nz
  unfold remR branch den at r
  unfold Regular at h
  linear_combination -4*r + (-4*(c A T)^2+3*c A T*c A U+5*c A T*c A X-3*c A U*c A X)/3*h

lemma Third.exceptional (H : Third S X T U) :
    ∃ j, j < U ∧ c A j = c A T ∧ ¬ S.Regular (c A X) j ∧ c A T = 2*c A X := by
  obtain ⟨j,⟨le,hn⟩,p⟩ := first (p:=fun i => i ≤ U ∧ ¬ S.Regular (c A X) i)
    ⟨U,le_refl U,H.abnormal⟩
  have prev : ∀ i, i < j → S.Regular (c A X) i := by
    intro i hi
    by_contra h
    exact p i hi ⟨hi.le.trans le,h⟩
  have r := H.relationR le
  have eq : c A j = c A T := by
    by_contra h
    exact hn (forcesRegular H.toPair.slopes.1 h r (H.relationV le prev))
  have lt : j < U := le.lt_of_ne (by rintro rfl; exact H.ut eq)
  refine ⟨j,lt,eq,hn,?_⟩
  unfold Regular at hn
  rw [eq] at hn r
  by_contra ne
  apply mul_ne_zero (mul_ne_zero H.toPair.tn (sub_ne_zero.mpr (Ne.symm ne))) (sub_ne_zero.mpr hn)
  unfold remR branch den at r
  linear_combination 12*r

lemma Third.radau (H : Third S X T U) :
    P (c A T) = 0 ∧ c A T = 2*c A X ∧
    c A U * (c A U - c A T)^2 * P (c A X) = (c A X)^3*P (c A U) := by
  obtain ⟨j,_,je,jn,tx⟩ := H.exceptional
  obtain ⟨p,q,h⟩ := S.eq5
  have rt := H.toPair.reg (le_refl T)
  have rx := S.errFirst H.pre
  have et := h T
  have ej := h j
  have ex := h X
  have eu := h U
  unfold Regular at rt jn
  rw [je] at ej jn
  have tt : 2*c A X*P (c A T) = (p+q*c A T)*(c A T*(3*c A X-2*c A T)) := by
    apply mul_right_cancel₀ H.tg
    linear_combination 2*c A X*et + (p+q*c A T)*rt
  have pq : p+q*c A T = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr jn)
    linear_combination S.g j*tt - 2*c A X*ej
  have pr : P (c A T) = 0 := by
    rw [pq,zero_mul] at et
    exact (mul_eq_zero.mp et).resolve_right H.tg
  refine ⟨pr,tx,?_⟩
  have pe : (c A X)^2*q = -2*P (c A X) := by
    rw [tx] at pq
    rw [rx] at ex
    apply mul_right_cancel₀ H.xg
    linear_combination 2*ex + c A X*S.g X*pq
  have r := H.relationR (le_refl U)
  rw [tx] at r
  have un := H.ut
  rw [tx] at un
  have ez : 2*c A X*S.err U = -(c A U*S.g U*(c A U-c A T)) := by
    rw [tx]
    apply mul_left_cancel₀ (mul_ne_zero H.toPair.xn (sub_ne_zero.mpr un.symm))
    unfold remR branch den at r
    linear_combination -4*r
  apply mul_right_cancel₀ H.ug
  linear_combination -(c A X)^3 * eu - (c A X)^3*S.err U*pq -
    c A X * (c A U-c A T)*S.err U*pe + (c A U-c A T)*P (c A X)*ez
end Single
end RK79
