module

public import RK79.Spaces

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

lemma pivotNZ {S : Space K n} (stable : ∀ w ∈ S, c A*w ∈ S)
    (mem : u-v ∈ S) (pv : Before i v) (hn : v i ≠ 0)
    (pi' : ∀ r ∈ S, Before i r → r i = 0) (x : K)
    (kill : ∀ j, c A j = x → u j = 0) : c A i ≠ x := by
  intro eq
  obtain ⟨r,hr,er⟩ := fibre stable mem x
  have e := pi' r hr (by
    intro j hj
    by_cases e : c A j = x
    · simp [(er j).1 e,kill _ e,pv j hj]
    · exact (er j).2 e)
  simp [(er i).1 eq,kill _ eq,hn] at e

lemma afterPivot {S : Space K n} {w : V K n}
    (mem : u-v ∈ S) (pv : Before j v) (hn : v j ≠ 0)
    (pj : ∀ r ∈ S, Before j r → r j = 0) (hr : u-w ∈ S)
    (hp : ∀ k, k ≤ i → w k = 0) : i < j := by
  by_contra! h
  have e : v-w ∈ S := by
    convert S.sub_mem hr mem using 1
    abel
  have eq := pj _ e (fun k hk => by simp [pv k hk,hp k (hk.le.trans h)])
  simp [hp j h,hn] at eq

/-- No C-stable R. Use the earliest detectable residual of c, then the
residual of c(c-x). The input (c-x/2)c(c-x) integrates to c²(c-x)²/4. -/
lemma notStable (ha : Explicit A) (hb : Seven A b) (small : finrank K (W A b) ≤ 3)
    (stable : ∀ v ∈ R A b, c A*v ∈ R A b) : False := by
  let S := R A b
  let T := W A b
  have st : ∀ v ∈ S, c A*v ∈ S := stable
  have inc : S ≤ T := rwle
  have nc : c A ∉ S := by
    intro e
    have hh := (wdata (inc e)).2.2.1
    rw [hb.c1] at hh
    norm_num at hh
  obtain ⟨i,g,mg,pg,gn,pi'⟩ := pivot nc
  let x := c A i
  have xn : x ≠ 0 := pivotNZ st mg pg gn pi' 0 (by simp)
  let w := A g - (1/2:K) • (c A*g)
  have aw : A (c A-g) ∈ T := (rdata mg).2.2
  have cw : c A*(c A-g) ∈ T := inc (st _ mg)
  have hw : w ∈ T := by
    convert T.add_mem (T.sub_mem (inc (yr ha hb)) aw) (T.smul_mem (1/2:K) cw) using 1
    dsimp [w,y]; rw [map_sub,mul_sub,← sq]; module
  have pw : Before i w := by
    intro k hk
    simp [w,pg k hk,ha k g (fun l hl => pg l (hl.trans hk))]
  have wn : w i ≠ 0 := by simp [w,ha i g pg,show c A i ≠ 0 from xn,gn]
  have ns : w ∉ S := fun e => wn (pi' w e pw)
  have sr : 2 ≤ finrank K S := by
    by_contra! lt
    have yr' : y A ∈ S := yr ha hb
    have ny : y A ∉ (⊥ : Space K n) := by simpa using ynz ha hb
    have get (u : V K n) (hu : u ∈ S) : ∃ a : K, u = a • y A := by
      obtain ⟨a,h⟩ := extract (bot_le : (⊥ : Space K n) ≤ S) yr' ny (by omega) hu
      exact ⟨a,sub_eq_zero.mp (show u-a • y A = 0 from h)⟩
    obtain ⟨a,e⟩ := get _ mg
    have ea : A (c A-g) ∈ S := by rw [e,map_smul]; exact S.smul_mem a (ayr ha hb)
    apply ns
    convert S.add_mem (S.sub_mem yr' ea) (S.smul_mem (1/2:K) (st _ mg)) using 1
    dsimp [w,y]; rw [map_sub,mul_sub,← sq]; module
  have elim (u : V K n) (hu : u ∈ T) (zero : ∀ k, k ≤ i → u k = 0) : u ∈ S := by
    obtain ⟨a,h⟩ := extract inc hw ns (show finrank K T ≤ finrank K S+1 from
      small.trans (by omega)) hu
    have e := pi' _ h (by intro k hk; simp [pw k hk,zero k hk.le])
    simp [zero i le_rfl,wn] at e
    simpa [e] using h
  let p := c A^2-x • c A
  have np : p ∉ S := by
    intro e
    have := poly3 ha hb 0 (-x) 1 0 (by simpa [p,sub_eq_add_neg,add_comm] using inc e)
    exact one_ne_zero this.2.2.1
  obtain ⟨j,f,mf,pf,fn,pj⟩ := pivot np
  have j0 : c A j ≠ 0 := pivotNZ st mf pf fn pj 0 (by intro k hk; simp [p,hk])
  have jx : c A j ≠ x := pivotNZ st mf pf fn pj x (by intro k hk; simp [p,hk,sq])
  have ij : i < j := by
    apply afterPivot mf pf fn pj (w := c A*g-x • g)
    · convert S.sub_mem (st _ mg) (S.smul_mem x mg) using 1
      dsimp [p]; rw [mul_sub,← sq]; module
    · intro k hk
      rcases hk.eq_or_lt with rfl|lt
      · simp [x]
      · simp [pg k lt]
  let D := fun r : V K n => A (c A*r-(x/2) • r) - (1/4:K) • (c A*(c A*r - x • r))
  have dp : D p ∈ T := by
    convert T.add_mem (T.sub_mem (qw ha hb) (T.smul_mem (3*x/2) (inc (zr ha hb))))
      (T.smul_mem (x^2/2) (inc (yr ha hb))) using 1
    dsimp [D,p,q,z,y]
    simp only [mul_sub,mul_smul_comm,← pow_succ',map_sub,map_smul,← sq]
    module
  have df : D f ∈ T := by
    have e := S.sub_mem (st _ mf) (S.smul_mem (x/2) mf)
    have ee : A (c A*(p-f)-(x/2) • (p-f)) ∈ T := (rdata e).2.2
    have cc := inc (st _ (S.sub_mem (st _ mf) (S.smul_mem x mf)))
    convert T.sub_mem dp (T.sub_mem ee (T.smul_mem (1/4:K) cc)) using 1
    dsimp [D]; simp only [map_sub,mul_sub,smul_sub]; abel
  have pre : Before j (D f) := by
    intro k hk
    dsimp only [D,Pi.sub_apply]
    rw [ha k (c A*f-(x/2) • f) (by intro l hl; simp [pf l (hl.trans hk)])]
    simp [pf k hk]
  have e := pj _ (elim _ df (fun k hk => pre k (hk.trans_lt ij))) pre
  have endz := ha j (c A*f-(x/2) • f) (by intro l hl; simp [pf l hl])
  simp only [D,endz,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul] at e
  rw [← sub_mul] at e
  simp [j0,sub_ne_zero.mpr jx,fn] at e

lemma rdim (ha : Explicit A) (hb : Seven A b) (small : finrank K (W A b) ≤ 3) :
    finrank K (R A b) ≤ 2 := by
  by_contra! e
  have h : R A b = W A b := Submodule.eq_of_le_of_finrank_le rwle (by omega)
  apply notStable ha hb small
  intro v hv
  rw [h]
  exact (rdata hv).2.1
end RK79
