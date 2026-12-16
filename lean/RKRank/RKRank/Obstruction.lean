module
public import RKRank.CertM2
public import RKRank.CertM3
public import RKRank.CertM4
public import RKRank.CertM5

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

def Qm (d e f g r : K) :=
  1/(r+5)-(d+e+f+g)/(r+4)+(d*e+(d+e)*(f+g)+f*g)/(r+3)
    -(d*e*(f+g)+(d+e)*f*g)/(r+2)+d*e*f*g/(r+1)

def Lm (f g r : K) := 1/(r+1)*(1/(r+4)-(f+g)/(r+3)+f*g/(r+2))

def cr (d a b c x y z : K) :=
  6*(b*z-c*y) - 4*d*(a*z-c*x) + 3*d^2*(a*y-b*x)

lemma crZero {d a b c x y z k l t : K} (kn : k ≠ 0)
    (p : 6*k+4*d*l+3*d^2*t = 0) (q : a*k+b*l+c*t = 0) (r : x*k+y*l+z*t = 0) :
    cr d a b c x y z = 0 := by
  apply mul_right_cancel₀ kn
  unfold cr
  linear_combination (b*z-c*y)*p+(3*d^2*y-4*d*z)*q+(4*d*c-3*d^2*b)*r

def DetM (d f g : K) :=
  cr d (Lm f g 2-d*Lm f g 1) (Lm f g 3-d*Lm f g 2) (Lm f g 4-d*Lm f g 3)
    (Lm f g 2/2) (Lm f g 3/3) (Lm f g 4/4)
def TestM (d f g : K) := Lm f g 4-2*d*Lm f g 3+d^2*Lm f g 2
def Obs (d e f g : K) := Qm d e f g 1 = 0 ∧ Qm d e f g 2 = 0 ∧ Qm d e f g 3 = 0 ∧
    (TestM d f g = 0 ∨ DetM d f g = 0)

variable {d e f g : K}

lemma Obs.swap (o : Obs d e f g) : Obs d e g f := by
  have q (r : K) : Qm d e g f r = Qm d e f g r := by unfold Qm;ring
  have l (r : K) : Lm g f r = Lm f g r := by unfold Lm;ring
  simpa only [Obs,TestM,DetM,q,l] using o

lemma Obs.one (o : Obs d e f g) (hg : g = 1) : False := by
  subst g
  obtain ⟨p,q,r,t⟩ := o
  unfold Qm at p q r
  have s : d+e+f-3/2 = 0 := by linear_combination 420*p-2100*q+2100*r
  have j : d*e+d*f+e*f-9/14 = 0 := by linear_combination 480*p-2220*q+2100*r
  have k : d*e*f-1/14 = 0 := by linear_combination 120*p-480*q+420*r
  have rd : 14*d^3-21*d^2+9*d-1 = 0 := by linear_combination 14*d^2*s-14*d*j+14*k
  have rz : 14*d^2+14*d*f-21*d+14*f^2-21*f+9 = 0 := by linear_combination 14*(d+f)*s-14*j
  rcases t with h|h
  · apply certM2 d f rd rz
    unfold TestM Lm at h
    linear_combination 2520*h
  · apply certM3 d f rd rz
    unfold DetM cr Lm at h
    linear_combination 4233600*h

lemma Obs.affine (o : Obs d e f g) (hg : 2+f-3*g = 0) : False := by
  have e' : g = (f+2)/3 := by linear_combination -hg/3
  subst g
  obtain ⟨p,q,r,t⟩ := o
  unfold Qm at p q r
  rcases t with h|h
  · apply certM4 d e f
    · linear_combination 180*p
    · linear_combination 1260*q
    · linear_combination 2520*r
    · unfold TestM Lm at h
      linear_combination 2520*h
  · apply certM5 d e f
    · linear_combination 180*p
    · linear_combination 1260*q
    · linear_combination 2520*r
    · unfold DetM cr Lm at h
      linear_combination 6350400*h
end RK79.Order8
