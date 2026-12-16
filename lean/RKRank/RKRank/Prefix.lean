module
public import RKRank.Weights

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

lemma cutLower (S : Space K n) (i : Fin n) :
    finrank K S ≤ finrank K (cut S (pt i)) + 1 := by
  by_cases h : ∃ v ∈ S, v i ≠ 0
  · obtain ⟨v,hv,ne⟩ := h
    have nn : v ∉ cut S (pt i) := fun e => ne e.2
    have le : S ≤ extS (cut S (pt i)) v := by
      intro u hu
      exact ext_iff.mpr ⟨u i/v i,sub_mem hu (smul_mem _ _ hv),
        by simp [LinearMap.mem_ker,pt_apply,ne]⟩
    rw [← ext_rank nn]
    exact Submodule.finrank_mono le
  have inc : S ≤ cut S (pt i) :=
    fun u hu => ⟨hu,show u i = 0 by by_contra n;exact h ⟨u,hu,n⟩⟩
  exact (Submodule.finrank_mono inc).trans (Nat.le_succ _)

lemma twoMasks {S : Space K n} {p r : Fin n → Prop} {m l : ℕ}
    (h : Rich A p m) (nz : ∀ i, p i → v i ≠ 0) (pw : Powers A S v m)
    (g : Rich A r l) (nu : ∀ i, r i → u i ≠ 0) (pu : Powers A S u l)
    (off : ∀ i, p i → u i = 0) :
    finrank K (mask (mask S p) r) + (m+l) ≤ finrank K S := by
  have a := powerCost h nz pw
  have pm : Powers A (mask S p) u l :=
    fun j hj => ⟨pu j hj,fun i hi => by simp [off i hi]⟩
  have d := powerCost g nu pm
  omega

lemma killSpace {S : Space K n} (h : finrank K S = 0) (hu : u ∈ S) : u = 0 := by
  rw [Submodule.finrank_eq_zero.mp h] at hu
  exact hu

lemma sevenCuts (S : Space K n) (bd : 8 ≤ finrank K S) (a b c d e f g : Fin n) :
    ∃ v ∈ S, v ≠ 0 ∧ v a = 0 ∧ v b = 0 ∧ v c = 0 ∧ v d = 0 ∧ v e = 0 ∧ v f = 0 ∧ v g = 0 := by
  let S1 := cut S (pt a)
  have h0 : finrank K S ≤ finrank K S1 + 1 := cutLower _ _
  let S2 := cut S1 (pt b)
  have h1 : finrank K S1 ≤ finrank K S2 + 1 := cutLower _ _
  let S3 := cut S2 (pt c)
  have h2 : finrank K S2 ≤ finrank K S3 + 1 := cutLower _ _
  let S4 := cut S3 (pt d)
  have h3 : finrank K S3 ≤ finrank K S4 + 1 := cutLower _ _
  let S5 := cut S4 (pt e)
  have h4 : finrank K S4 ≤ finrank K S5 + 1 := cutLower _ _
  let S6 := cut S5 (pt f)
  have h5 : finrank K S5 ≤ finrank K S6 + 1 := cutLower _ _
  let S7 := cut S6 (pt g)
  have h6 : finrank K S6 ≤ finrank K S7 + 1 := cutLower _ _
  have nz : S7 ≠ ⊥ := fun h => by have := Submodule.finrank_eq_zero.mpr h;omega
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨⟨⟨⟨⟨⟨⟨h,z1⟩,z2⟩,z3⟩,z4⟩,z5⟩,z6⟩,z7⟩ := hv
  exact ⟨v,h,nv,z1,z2,z3,z4,z5,z6,z7⟩

variable {a l k : K} {s t : Fin n}

lemma packOf (h : Rich A (early A j) 4) : ∃ x v w t, Pack A j x v w t := by
  obtain ⟨x,⟨nx,lx⟩,v,⟨⟨nv,lv⟩,vx⟩,w,⟨⟨⟨nw,lw⟩,wx⟩,wv⟩,
    t,⟨⟨⟨⟨nt,lt⟩,tx⟩,tv⟩,tw⟩,_⟩ := h
  exact ⟨x,v,w,t,⟨nx,nv,nw,nt,vx,wx,wv,tx,tv,tw⟩,lx,lv,lw,lt⟩

namespace Full
variable (h : Full A b a l k i j s t)
include h
lemma zero3 : Rich A (fun r => y A r = 0 ∧ r ≤ j) 3 := by
  rw [Rich]
  refine ⟨0,⟨y0 h.ex,Fin.zero_le _⟩,?_⟩
  rw [c0 h.ex]
  exact ⟨i,⟨⟨h.d.1,h.lt.le⟩,h.d.2⟩,j,⟨⟨⟨h.e.1,le_rfl⟩,h.e.2⟩,h.ne⟩,trivial⟩

lemma pref (m : ℕ) (hm : 5 ≤ m) : finrank K (tail A m j) + 7 ≤ finrank K (E A m) := by
  have d := twoMasks h.zero3 (fun _ _ => one_ne_zero)
    (powersE ((hone A).mem le_rfl) (by omega : 0+3 ≤ m+1)) (earlyData h.toShape h.toTwo).1
    (fun _ e => e.1) (powersE ((hy A).mem le_rfl) (by omega : 2+4 ≤ m+1)) (fun _ e => e.1)
  have inc : tail A m j ≤ mask (mask (E A m) (fun r => y A r = 0 ∧ r ≤ j)) (early A j) :=
    fun _ hv => ⟨⟨tmem hv,fun r e => through hv r e.2⟩,fun r e => through hv r e.2.le⟩
  exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono inc) _) d

lemma delayedVector (few : ¬ Rich A (early A j) 5) :
    ∃ v ∈ tail A 4 j, v s ≠ 0 ∨ v t ≠ 0 := by
  obtain ⟨x,r,w,u,p⟩ := packOf (earlyData h.toShape h.toTwo).1
  have three : Rich A (early A j) 3 :=
    ⟨x,⟨p.nx,p.lx⟩,r,⟨⟨p.nv,p.lv⟩,p.vx⟩,w,⟨⟨⟨p.nw,p.lw⟩,p.wx⟩,p.wv⟩,trivial⟩
  have d := twoMasks (h.toRule.rich h.ex) (fun _ _ => one_ne_zero) (pwOne A 4) three
    (fun _ e => e.1) (powersE ((hy A).mem le_rfl) (by decide : 2+3 ≤ 4+1)) (fun _ e => e)
  have bd := h.toThin.four
  obtain ⟨v,mv,nv,z0,zi,zj,zx,zr,zw,zu⟩ := sevenCuts (E A 4) (by omega) 0 i j x r w u
  have cc := h.cc (emono A (by decide : 4 ≤ 5) mv)
  have same : Same A v := fun i j ni nj e => cc i j e (by simp [ni,nj])
  have act := p.transfer few same zx zr zw zu
  have off (r : Fin n) (yr : y A r = 0) (x : Fin n) (yx : y A x = 0)
      (e : c A r = c A x) (z : v x = 0) : v r = 0 := (cc r x e (by simp [yr,yx])).trans z
  have cz (r : Fin n) (yr : y A r = 0) (cr : c A r = 0) : v r = 0 :=
    off r yr 0 (y0 h.ex) (by rw [cr,c0 h.ex]) z0
  refine ⟨v,⟨mv,?_⟩,?_⟩
  · intro r hr
    rcases hr.eq_or_lt with rfl|lt
    · exact zj
    by_cases yr : y A r = 0
    · by_cases cr : c A r = 0
      · exact cz r yr cr
      exact off r yr i h.d.1 (h.mid r lt ⟨yr,cr⟩) zi
    exact act r lt yr
  · by_contra! z
    apply nv
    refine killSpace (S:=mask (mask (E A 4) (fun i => y A i = 0)) (early A j))
      (by omega) ⟨⟨mv,?_⟩,fun r e => act r e.2 e.1⟩
    intro r yr
    by_cases cr : c A r = 0
    · exact cz r yr cr
    rcases h.cover r ⟨yr,cr⟩ with e|e|e|e
    · exact off r yr i h.d.1 e zi
    · exact off r yr j h.e.1 e zj
    · exact off r yr s h.f.1 e z.1
    · exact off r yr t h.g.1 e z.2
end Full
end RK79.Order8
