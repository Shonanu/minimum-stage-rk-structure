module
public import RKRank.Moments8
public import RKRank.CertS1
public import RKRank.CertS2
public import RKRank.CertS3

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}

set_option maxHeartbeats 30000000

def U0 (x w : K) (k : K) :=
  1/(k+5)-(3*x+w)/(k+4)+(2*x^2+3*x*w)/(k+3)-2*x^2*w/(k+2)
def V0 (x : K) (k : K) := 1/(4*(k+5))-x/(k+4)+x^2/(k+3)
def U3 (x w : K) : Triple K := (U0 x w 0,U0 x w 1,U0 x w 2)
def V3 (x : K) : Triple K := (V0 x 0,V0 x 1,V0 x 2)
def UA (x w : K) := col (U3 x w) (U0 x w 3)
def VA (x : K) := col (V3 x) (V0 x 3)
def UC (x w : K) := shiftM (U3 x w) (U0 x w 3)
def VC (x : K) := shiftM (V3 x) (V0 x 3)

lemma firstMinor {x w : K} (xn : x ≠ 0)
    (a : det (V3 x) (UA x w) (VA x) = 0)
    (b : det (U3 x w) (V3 x) (UA x w) = 0)
    (c : det (V3 x) (UC x w) (UA x w) = 0) : False := by
  simp only [det,UA,VA,UC,col,shiftM,U3,V3,U0,V0] at a b c
  apply certS1 x
  · apply mul_left_cancel₀ (pow_ne_zero 2 xn)
    linear_combination 508032000*a
  · apply mul_left_cancel₀ xn
    linear_combination -127008000*x*(140*x^3-126*x^2+36*x-3)*b +
      127008000*(3920*x^6-7560*x^5+5460*x^4-2016*x^3+432*x^2-54*x+3)*c

lemma secondMinor {x : K} (xn : x ≠ 0)
    (a : det (V3 x) (VC x) (VA x) = 0)
    (b : H (V3 x)*H (VA x) = 0) : False := by
  simp only [det,H,VA,VC,col,shiftM,V3,V0] at a b
  apply certS2 x
  · apply mul_left_cancel₀ (pow_ne_zero 2 xn)
    linear_combination 508032000*a
  · linear_combination 853493760000*b

lemma thirdMinor {x w : K} (xn : x ≠ 0)
    (a : det (U3 x w) (UA x w) (VA x) = 0)
    (b : det (UC x w) (UA x w) (VA x) = 0)
    (c : H (U3 x w)*H (UA x w) = 0) : False := by
  simp only [det,H,UA,VA,UC,col,shiftM,U3,V3,U0,V0] at a b c
  apply certS3 w x
  · linear_combination 508032000*a
  · apply mul_left_cancel₀ xn
    linear_combination -508032000*b
  · linear_combination 53343360000*c
end RK79.Order8
