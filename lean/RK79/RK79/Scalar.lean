module

public import RK79.Low

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def LF (f : K) (m : K) := (1-2*f)/(m+1) + 2*f/(m+2) - 1/(m+3)
def other (d e : K) := 12/7-d-e
def g1 (d f : K) := LF f 4 - d * LF f 3
def g2 (d f : K) := LF f 3 - d * LF f 2
def h1 (d f : K) := 4 * LF f 4 - 7*d*LF f 3 + 3*d^2*LF f 2
def h2 (d f : K) := 3 * LF f 3 - 5*d*LF f 2 + 2*d^2*LF f 1
def Q (d e : K) := -30+60*(d+e)-35*(d^2+d*e+e^2)

lemma Qeq {d e : K} (hp : P d = 0) (he : P e = 0) (ne : e ≠ d) : Q d e = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  unfold P at hp he
  unfold Q
  linear_combination he - hp

lemma pr34 {s : K} (hp : P s = 0) :
    P (3*s/4) ≠ 0 := by
  intro hz
  simp only [P] at *
  apply one_ne_zero (α := K)
  linear_combination (-5383665*s^2/377648 + 4426245*s/188824 - 716013/94412)*hp + (797580*s^2/23603 - 855720*s/23603 + 184904/23603)*hz

lemma prInt {s : K} (hp : P s = 0) :
    -35*s^2/4+(60-35*s)*s/3+(-30+60*s-35*s*s)/2 ≠ 0 := by
  intro hz
  simp only [P] at *
  apply one_ne_zero (α := K)
  linear_combination (113295*s/8896 - 34933/4448)*hp + (-26145*s^2/2224 + 13233*s/1112 - 2403/1112)*hz

lemma prHalf {s : K} (hp : P s = 0) :
    P (s/2) ≠ 0 := by
  intro hz
  simp only [P] at *
  apply one_ne_zero (α := K)
  linear_combination (-3045*s^2/2512 + 4905*s/1256 - 1951/628)*hp + (3045*s^2/314 - 2295*s/157 + 527/157)*hz

lemma lagNz {d e : K} (hp : P d = 0) (hq : Q d e = 0) :
    1/4-(d+e)/3+d*e/2 ≠ 0 := by
  intro hz
  simp only [P,Q] at *
  apply one_ne_zero (α := K)
  linear_combination (-60*d/7 - 60*e/7 + 496/49)*hp + (60*d^2/7 - 496*d/49 + 144/49)*hq + (600*d*e - 2160*d/7 - 2160*e/7 + 9540/49)*hz

lemma ellNz {d e : K} (hp : P d = 0) (hq : Q d e = 0) :
    g1 d (other d e) - d*g2 d (other d e) ≠ 0 := by
  intro hz
  simp only [P,Q,g1,g2,LF,other] at *
  apply one_ne_zero (α := K)
  linear_combination (-25725*d^2*e/628 + 15925*d^2/628 - 25725*d*e^2/628 + 245*d*e/4 - 3360*d/157 - 245*e^2/157 + 6195*e/628 - 1223/628)*hp + (1575*d^2/314 - 1631*d/157 + 749/157)*hq + (-2701125*d^2*e/314 + 1672125*d^2/314 + 643125*d*e/157 - 205800*d/157 + 407925*e/157 - 417375/157)*hz

lemma detNz {d e : K} (hp : P d = 0) (hq : Q d e = 0) :
    g1 d (other d e)*h2 d (other d e)-g2 d (other d e)*h1 d (other d e) ≠ 0 := by
  intro hz
  simp only [P,Q,g1,g2,h1,h2,LF,other] at *
  apply one_ne_zero (α := K)
  linear_combination (-37975*d^4*e/8 + 8575*d^4/2 - 37975*d^3*e^2/4 + 147875*d^3*e/6 - 86975*d^3/6 - 37975*d^2*e^3/8 + 224525*d^2*e^2/8 - 165105*d^2*e/4 + 53585*d^2/3 + 184975*d*e^3/24 - 1227905*d*e^2/48 + 27145*d*e - 111065*d/12 - 10045*e^3/4 + 152285*e^2/24 - 16390*e/3 + 6321/4)*hp + (-805*d^2*e/3 + 2065*d^2/12 + 735*d*e/2 - 957*d/4 - 112*e + 75)*hq + (-19936875*d^2*e/2 + 9003750*d^2 + 10014375*d*e - 9003750*d - 918750*e + 808500)*hz

lemma coeff1 {p : K} 
    (ha : p = 0) :
    p = 0 := by
  exact ha

lemma coeff2 {p q a b : K} (nba : b ≠ a)
    (ha : p+q*a = 0)
    (hb : p+q*b = 0) :
    p = 0 ∧ q = 0 := by
  have lb : (q) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nba)
    linear_combination hb - ha
  have m1 := coeff1  lb
  have e1 : q = 0 := by exact m1
  exact ⟨by simpa [e1] using ha,e1⟩

lemma coeff3 {p q r a b c : K} (nba : b ≠ a) (nca : c ≠ a) (ncb : c ≠ b)
    (ha : p+q*a+r*a^2 = 0)
    (hb : p+q*b+r*b^2 = 0)
    (hc : p+q*c+r*c^2 = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have lb : (q+r*a^1)+(r)*b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nba)
    linear_combination hb - ha
  have lc : (q+r*a^1)+(r)*c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nca)
    linear_combination hc - ha
  obtain ⟨m1,m2⟩ := coeff2 ncb lb lc
  have e2 : r = 0 := by exact m2
  have e1 : q = 0 := by simpa  [e2] using m1
  exact ⟨by simpa [e1,e2] using ha,e1,e2⟩

lemma coeff4 {p q r s a b c d : K} (nba : b ≠ a) (nca : c ≠ a) (ncb : c ≠ b) (nda : d ≠ a) (ndb : d ≠ b) (ndc : d ≠ c)
    (ha : p+q*a+r*a^2+s*a^3 = 0)
    (hb : p+q*b+r*b^2+s*b^3 = 0)
    (hc : p+q*c+r*c^2+s*c^3 = 0)
    (hd : p+q*d+r*d^2+s*d^3 = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  have lb : (q+r*a^1+s*a^2)+(r+s*a^1)*b+(s)*b^2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nba)
    linear_combination hb - ha
  have lc : (q+r*a^1+s*a^2)+(r+s*a^1)*c+(s)*c^2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nca)
    linear_combination hc - ha
  have ld : (q+r*a^1+s*a^2)+(r+s*a^1)*d+(s)*d^2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nda)
    linear_combination hd - ha
  obtain ⟨m1,m2,m3⟩ := coeff3 ncb ndb ndc lb lc ld
  have e3 : s = 0 := by exact m3
  have e2 : r = 0 := by simpa  [e3] using m2
  have e1 : q = 0 := by simpa  [e2,e3] using m1
  exact ⟨by simpa [e1,e2,e3] using ha,e1,e2,e3⟩

lemma coeff5 {p q r s t a b c d e : K} (nba : b ≠ a) (nca : c ≠ a) (ncb : c ≠ b) (nda : d ≠ a) (ndb : d ≠ b) (ndc : d ≠ c) (nea : e ≠ a) (neb : e ≠ b) (nec : e ≠ c) (ned : e ≠ d)
    (ha : p+q*a+r*a^2+s*a^3+t*a^4 = 0)
    (hb : p+q*b+r*b^2+s*b^3+t*b^4 = 0)
    (hc : p+q*c+r*c^2+s*c^3+t*c^4 = 0)
    (hd : p+q*d+r*d^2+s*d^3+t*d^4 = 0)
    (he : p+q*e+r*e^2+s*e^3+t*e^4 = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
  have lb : (q+r*a^1+s*a^2+t*a^3)+(r+s*a^1+t*a^2)*b+(s+t*a^1)*b^2+(t)*b^3 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nba)
    linear_combination hb - ha
  have lc : (q+r*a^1+s*a^2+t*a^3)+(r+s*a^1+t*a^2)*c+(s+t*a^1)*c^2+(t)*c^3 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nca)
    linear_combination hc - ha
  have ld : (q+r*a^1+s*a^2+t*a^3)+(r+s*a^1+t*a^2)*d+(s+t*a^1)*d^2+(t)*d^3 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nda)
    linear_combination hd - ha
  have le : (q+r*a^1+s*a^2+t*a^3)+(r+s*a^1+t*a^2)*e+(s+t*a^1)*e^2+(t)*e^3 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nea)
    linear_combination he - ha
  obtain ⟨m1,m2,m3,m4⟩ := coeff4 ncb ndb ndc neb nec ned lb lc ld le
  have e4 : t = 0 := by exact m4
  have e3 : s = 0 := by simpa  [e4] using m3
  have e2 : r = 0 := by simpa  [e3,e4] using m2
  have e1 : q = 0 := by simpa  [e2,e3,e4] using m1
  exact ⟨by simpa [e1,e2,e3,e4] using ha,e1,e2,e3,e4⟩


lemma noFactor {s a l k : K} (sn : s ≠ 0) (hp : P s = 0) (hn : Kval a l k s ≠ 0)
    (hj : Jval a l k s = 0) (u v w : K)
    (c0 : w*k = 0) (c1 : w*l+v*k-4 = 0)
    (c2 : w*a+v*l+u*k+30 = 0) (c3 : v*a+u*l-60 = 0)
    (c4 : u*a+35 = 0) : False := by
  have mul (x : K) : (u*x^2+v*x+w)*Kval a l k x = x*P x := by
    unfold Kval P
    linear_combination c0 + x*c1 + x^2*c2 + x^3*c3 + x^4*c4
  have ss : u*s^2+v*s+w = 0 := (mul_eq_zero.mp ((mul s).trans (by rw [hp,mul_zero]))).resolve_right hn
  have j : a*s^2/4+l*s/3+k/2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 sn)
    unfold Jval at hj
    linear_combination hj
  rcases mul_eq_zero.mp c0 with hw|hk
  · subst w
    have vs : v+u*s = 0 := by apply mul_left_cancel₀ sn; linear_combination ss
    apply prInt hp
    linear_combination u*j - s^2/4*c4 - s/3*(c3 - a*vs + s*c4) -
      (c2 - l*vs + s*(c3 - a*vs + s*c4))/2
  · have kv : Kval a l k (3*s/4) = 0 := by
      unfold Kval
      linear_combination 9/4*j - 1/8*hk
    have e := mul (3*s/4)
    rw [kv,mul_zero] at e
    exact (mul_ne_zero (by exact div_ne_zero (mul_ne_zero (by norm_num) sn) (by norm_num)) (pr34 hp)) e.symm
end RK79
