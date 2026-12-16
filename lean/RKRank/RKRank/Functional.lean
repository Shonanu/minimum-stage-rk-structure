module
public import RKRank.Early
public import RKRank.Obstruction

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

def Dfun (A : Op K n) (b : Wt K n) (f g : K) : Wt K n where
  toFun v := b (c A^2*A v) - (f+g)*b (c A*A v) + f*g*b (A v)
  map_add' := by intros; simp [mul_add];ring
  map_smul' := by intros; simp;ring

lemma Dmem (hb : Eight A b) (f g : K) (hu : u ∈ E A 4) :
    Dfun A b f g u = (b u-b (c A^3*u))/3 -
      (f+g)*((b u-b (c A^2*u))/2)+f*g*(b u-b (c A*u)) := by
  simp only [Dfun,LinearMap.coe_mk,AddHom.coe_mk,hb.d2 hu,
    hb.d1 (emono _ (by decide : 4 ≤ 5) hu),hb.d0 (emono _ (by decide : 4 ≤ 6) hu)]

lemma Dpow (hb : Eight A b) (f g : K) (r : ℕ) (hr : r ≤ 4 := by decide) :
    Dfun A b f g (c A^r) = Lm f g r := by
  rw [Dmem hb _ _ ((hpow A r).mem hr),← pow_add,← pow_add,← pow_succ',
    hb.mom r (by omega),hb.mom (3+r) (by omega),hb.mom (2+r) (by omega),hb.mom (r+1) (by omega)]
  unfold Lm
  interval_cases r <;> norm_num <;> ring

lemma Dw (hb : Eight A b) (f g : K) (hu : u ∈ W A b) : Dfun A b f g u = 0 := by
  obtain ⟨e,_,n,n',n''⟩ := wdata hu
  simp [Dmem hb f g e,n,n',n'',extra hu]

lemma Dcub (h : Thin A b) (f g a l k p r : K) :
    Dfun A b f g (A (cub A a l k p r)) =
      a/4*Lm f g 4 + l/3*Lm f g 3 + k/2*Lm f g 2 := by
  have he := Dw h.ord f g (cubW h a l k p r)
  rw [map_sub] at he
  rw [sub_eq_zero.mp he]
  simp only [prim,map_add,map_smul,smul_eq_mul,Dpow h.ord f g 4,
    Dpow h.ord f g 3,Dpow h.ord f g 2]
  push_cast; rfl

lemma Dnxt (h : Thin A b) (f g a l k d : K) :
    Dfun A b f g (nxt A d (gap A a l k)) =
     a*Lm f g 4 + (l-d*a)*Lm f g 3+(k-d*l)*Lm f g 2-d*k*Lm f g 1 := by
  have h1 := Dw h.ord f g (rdata h.cy).2.1
  have h2 := Dw h.ord f g (rwle h.cy)
  have h3 : Dfun A b f g (c A) = Lm f g 1 := by simpa using Dpow h.ord f g 1
  have q : c A * c A ^ 3 = c A^4 := by ring
  have p : c A * c A ^ 2 = c A^3 := by ring
  simp only [nxt,gap,mul_add,mul_sub,mul_smul_comm,q,p,← sq,map_sub,map_add,map_smul,smul_eq_mul,
    h1,h2,h3,Dpow h.ord f g 4,Dpow h.ord f g 3,Dpow h.ord f g 2]
  push_cast;ring

namespace Full
variable {a l k : K} {s t : Fin n} (h : Full A b a l k i j s t)
include h
lemma dZero (hu : u ∈ E A 4) (p : Before j u) :
    Dfun A b (c A s) (c A t) u = 0 := by
  let f := c A s
  let g := c A t
  let L := c A^2*A u - (f+g) • (c A*A u) + (f*g) • A u
  have val (r : Fin n) : L r = (c A r-f)*(c A r-g)*A u r := by simp [L];ring
  have cc := h.cc (Estep hu)
  have z (r : Fin n) (hr : r ≤ j) : A u r = 0 :=
    h.ex _ _ (fun m hm => p _ (hm.trans_le hr))
  have e : b L = 0 := h.quadrature (fun x y e yz => by simp [val,e,cc x y e yz])
    (by simp [val,z 0 (Fin.zero_le _)]) (by simp [val,z i h.lt.le]) (by simp [val,z j le_rfl])
    (by simp [val,f]) (by simp [val,g])
  simpa only [L,f,g,Dfun,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_sub,map_smul,smul_eq_mul] using e

lemma quadM (r : ℕ) (hr : r ≤ 3) (nr : r ≠ 0) :
    Qm (c A i) (c A j) (c A s) (c A t) r = 0 := by
  let d := c A i
  let e := c A j
  let f := c A s
  let g := c A t
  let L := c A^(r+4)-(d+e+f+g) • c A^(r+3)+(d*e+(d+e)*(f+g)+f*g) • c A^(r+2)
    -(d*e*(f+g)+(d+e)*f*g) • c A^(r+1)+(d*e*f*g) • c A^r
  have val (x : Fin n) : L x =
      (c A x-d)*(c A x-e)*(c A x-f)*(c A x-g)*c A x^r := by
    simp [L,pow_add];ring
  have z : b L = 0 := h.quadrature (fun x y e _ => by simp [val,e])
    (by simp [val,c0 h.ex,zero_pow nr]) (by simp [val,d]) (by simp [val,e])
    (by simp [val,f]) (by simp [val,g])
  simp only [L,map_add,map_sub,map_smul,smul_eq_mul,h.ord.mom (r+4) (by omega),
    h.ord.mom (r+3) (by omega),h.ord.mom (r+2) (by omega),h.ord.mom (r+1) (by omega),
    h.ord.mom r (by omega)] at z
  push_cast at z
  unfold Qm
  dsimp only [d,e,f,g] at z
  convert z using 1
  ring

lemma obstruction (few : ¬ Rich A (early A j) 5) : Obs (c A i) (c A j) (c A s) (c A t) := by
  refine ⟨by simpa using h.quadM 1 (by decide) (by decide),
    by simpa using h.quadM 2 (by decide) (by decide),
    by simpa using h.quadM 3 (by decide) (by decide),?_⟩
  rcases (earlyData h.toShape h.toTwo).2 few with ⟨jd,p1,p2⟩|⟨p,r,pre⟩
  · have g := gapMem A a l k
    have e1 := h.dZero (Estep g) p1
    have e2 := h.dZero (nxtMem _ g) p2
    rw [gapCub,Dcub h.toThin] at e1
    rw [Dnxt h.toThin] at e2
    right
    unfold DetM
    apply crZero (l:=l) (t:=a) h.toShape.kNZ
    · apply mul_right_cancel₀ (pow_ne_zero 2 h.d.2)
      unfold Jval at jd
      linear_combination 12*jd
    · linear_combination e2
    · linear_combination e1
  · have z := h.dZero (Estep (cubMem _ _ _ _ _ _)) pre
    rw [Dcub h.toThin] at z
    left
    unfold TestM
    linear_combination 4*z
end Full
end RK79.Order8
