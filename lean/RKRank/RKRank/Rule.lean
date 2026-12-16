module
public import RKRank.Support

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

variable {a l k : K} {s t : Fin n}

lemma pwOne (A : Op K n) (m : ℕ) : Powers A (E A m) 1 (m+1) :=
  powersE ((hone A).mem le_rfl) (by omega)

lemma ccOne (A : Op K n) : CC A 1 := by intro i j _ _;rfl

def Active (A : Op K n) (i : Fin n) := y A i ≠ 0

namespace Shape
variable (h : Shape A b a l k)
include h

lemma few : ¬ Rich A (Active A) 6 := by
  intro six
  have cc : ∀ v ∈ E A 5, CC A v := by
    intro v hv
    apply forceCC h.toThin.five _ hv
    intro D inc
    exact doubleCost six (fun _ _ => one_ne_zero)
      (powersCC (pwOne A 5) (ccOne A) inc) h.three (fun _ h => h)
      (powersCC (powersE (gateMem A a l k) (by decide : 2+3 ≤ 5+1)) h.gcc inc)
      (fun _ n => h.off n)
  have cost := doubleCost six (fun _ _ => one_ne_zero) (pwOne A 5)
    (h.fourSupport cc) (fun _ h => h)
    (powersE (gateMem A a l k) (by decide : 2+4 ≤ 5+1)) (fun _ n => h.off n)
  have := h.toThin.five
  omega

lemma kill (cc : CC A u) (z : ∀ i, y A i = 0 → u i = 0) : b u = 0 :=
  annihilate (k:=5) (v:=y A) h.few (fun i j ni nj e =>
    ⟨h.ycc i j e (by simp [ni,nj]),cc i j e (by simp [ni,nj])⟩)
    z (fun j hj => ym h.ord j hj.le)

lemma newOff (d e f : K) : ∃ i, Off A i ∧ c A i ≠ d ∧ c A i ≠ e ∧ c A i ≠ f := by
  by_contra ne
  let L := (1:K) • c A^4 + (-(d+e+f)) • c A^3 + (d*e+d*f+e*f) • c A^2 + (-(d*e*f)) • c A
  have val (i : Fin n) : L i = (c A i-d)*(c A i-e)*(c A i-f)*c A i := by simp [L];ring
  have z (j : ℕ) (_ : j ≤ 3) : b (c A^j*L) = 0 := by
    apply h.kill (fun i r eq _ => by simp [val,eq])
    intro i yi
    by_cases n : c A i = 0
    · simp [val,n]
    by_cases x : c A i = d
    · simp [val,x]
    by_cases y' : c A i = e
    · simp [val,y']
    have cf : c A i = f := by by_contra h;exact ne ⟨i,⟨yi,n⟩,x,y',h⟩
    simp [val,cf]
  exact one_ne_zero (poly4 h.ord z).1
end Shape

structure Rule (A : Op K n) (i j s t : Fin n) : Prop extends Two A i j where
  f : Off A s
  g : Off A t
  fd : c A s ≠ c A i
  fe : c A s ≠ c A j
  gd : c A t ≠ c A i
  ge : c A t ≠ c A j
  gf : c A t ≠ c A s
  js : j < s
  st : s < t
  early : ∀ r, r < s → Off A r → c A r = c A i ∨ c A r = c A j

lemma Shape.rule (h : Shape A b a l k) : ∃ i j s t, Rule A i j s t := by
  obtain ⟨x,hx,_⟩ := h.newOff 0 0 0
  obtain ⟨i,di,pi'⟩ := first (p:=Off A) ⟨x,hx⟩
  obtain ⟨j,⟨dj,ne,_,_⟩,pj⟩ := first (h.newOff (c A i) (c A i) (c A i))
  obtain ⟨s,⟨ds,fd,fe,_⟩,ps⟩ := first (h.newOff (c A i) (c A j) (c A j))
  obtain ⟨t,⟨dt,gd,ge,gf⟩,pt'⟩ := first (h.newOff (c A i) (c A j) (c A s))
  have mid (u : Fin n) (hu : u < j) (he : Off A u) : c A u = c A i := by
    by_contra n
    exact pj u hu ⟨he,n,n,n⟩
  have early (u : Fin n) (hu : u < s) (he : Off A u) : c A u = c A i ∨ c A u = c A j := by
    by_contra! n
    exact ps u hu ⟨he,n.1,n.2,n.2⟩
  refine ⟨i,j,s,t,⟨di,dj,ne,?_,pi',mid⟩,ds,dt,fd,fe,gd,ge,gf,?_,?_,early⟩
  · exact lt_of_not_ge fun le => le.eq_or_lt.elim (fun e => ne (congrArg _ e)) (fun l => pi' j l dj)
  · exact lt_of_not_ge fun le => le.eq_or_lt.elim (fun e => fe (congrArg _ e)) (fun l => fd (mid s l ds))
  · exact lt_of_not_ge fun le => le.eq_or_lt.elim (fun e => gf (congrArg _ e))
      (fun l => (early t l dt).elim gd ge)

lemma Rule.rich (r : Rule A i j s t) (ha : Explicit A) : Rich A (fun i => y A i = 0) 5 := by
  rw [Rich]
  refine ⟨0,y0 ha,?_⟩
  rw [c0 ha]
  exact ⟨i,r.d,j,⟨r.e,r.ne⟩,s,⟨⟨r.f,r.fd⟩,r.fe⟩,t,⟨⟨⟨r.g,r.gd⟩,r.ge⟩,r.gf⟩,trivial⟩

structure Full (A : Op K n) (b : Wt K n) (a l k : K) (i j s t : Fin n) : Prop
    extends Shape A b a l k, Rule A i j s t where
  act4 : Rich A (Active A) 4

namespace Full
variable (h : Full A b a l k i j s t)
include h
lemma cc (hv : v ∈ E A 5) : CC A v := by
  apply forceCC h.toThin.five _ hv
  intro D inc
  exact doubleCost (h.toRule.rich h.ex) (fun _ _ => one_ne_zero)
    (powersCC (powersE ((hone A).mem le_rfl) (by decide : 0+5 ≤ 5+1)) (ccOne A) inc)
    h.act4 (fun _ h => h) (powersCC (powersE ((hy A).mem le_rfl)
      (by decide : 2+4 ≤ 5+1)) h.toShape.ycc inc) (fun _ hz => hz)

lemma cover (r : Fin n) (off : Off A r) :
    c A r = c A i ∨ c A r = c A j ∨ c A r = c A s ∨ c A r = c A t := by
  by_contra! ne
  have six : Rich A (fun i => y A i = 0) 6 := by
    rw [Rich]
    refine ⟨0,y0 h.ex,?_⟩
    rw [c0 h.ex]
    exact ⟨i,h.d,j,⟨h.e,h.ne⟩,s,⟨⟨h.f,h.fd⟩,h.fe⟩,t,⟨⟨⟨h.g,h.gd⟩,h.ge⟩,h.gf⟩,
      r,⟨⟨⟨⟨off,ne.1⟩,ne.2.1⟩,ne.2.2.1⟩,ne.2.2.2⟩,trivial⟩
  have cost := doubleCost six (fun _ _ => one_ne_zero) (pwOne A 5) h.act4 (fun _ h => h)
    (powersE ((hy A).mem le_rfl) (by decide : 2+4 ≤ 5+1)) (fun _ hz => hz)
  have := h.toThin.five
  omega

lemma quadrature (cc : CC A u) (z0 : u 0 = 0) (zi : u i = 0) (zj : u j = 0)
    (zs : u s = 0) (zt : u t = 0) : b u = 0 := by
  apply h.toShape.kill cc
  intro r yr
  have e (p : Fin n) (yp : y A p = 0) (cp : c A r = c A p) (z : u p = 0) :
      u r = 0 := (cc r p cp (by simp [yr,yp])).trans z
  by_cases cr : c A r = 0
  · exact e 0 (y0 h.ex) (by rw [cr,c0 h.ex]) z0
  rcases h.cover r ⟨yr,cr⟩ with eq|eq|eq|eq
  · exact e i h.d.1 eq zi
  · exact e j h.e.1 eq zj
  · exact e s h.f.1 eq zs
  · exact e t h.g.1 eq zt
end Full
end RK79.Order8
