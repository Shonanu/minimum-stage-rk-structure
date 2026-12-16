module

public import RKRank.Growth

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

def test3 (A : Op K n) (b : Wt K n) : Wt K n where
  toFun v := b (c A^3*v)
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

def W (A : Op K n) (b : Wt K n) := cut (RK79.W A b) (test3 A b)
lemma wdata (h : v ∈ W A b) :
    v ∈ E A 4 ∧ v 0 = 0 ∧ b v = 0 ∧ b (c A*v) = 0 ∧ b (c A^2*v) = 0 :=
  RK79.wdata h.1

lemma extra (h : v ∈ W A b) : b (c A^3*v) = 0 := h.2

def R (A : Op K n) (b : Wt K n) : Space K n where
  carrier := {v | v ∈ W A b ∧ c A*v ∈ W A b ∧ A v ∈ W A b}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨a,h,i⟩ ⟨a',h',i'⟩
    exact ⟨add_mem a a',by rw [mul_add];exact add_mem h h',by rw [map_add];exact add_mem i i'⟩
  smul_mem' := by
    rintro r v ⟨a,h,i⟩
    exact ⟨smul_mem _ r a,by rw [mul_smul_comm];exact smul_mem _ r h,by rw [map_smul];exact smul_mem _ r i⟩

lemma rdata (h : v ∈ R A b) : v ∈ W A b ∧ c A*v ∈ W A b ∧ A v ∈ W A b := h
lemma rwle : R A b ≤ W A b := fun _ h => (rdata h).1
lemma wele : W A b ≤ E A 4 := fun _ h => (wdata h).1


lemma inW {k : ℕ} (h : Hom A k v 0) (hb : Eight A b) (e : v 0 = 0)
    (le : k ≤ 4 := by decide) : v ∈ W A b := by
  refine ⟨h.inW hb.seven e le,show b (c A^3*v) = 0 from ?_⟩
  rw [((hpow A 3).prod h).eval8 hb (by omega),mul_zero,zero_div]

lemma inR {k : ℕ} (h : Hom A k v 0) (ha : Explicit A) (hb : Eight A b) (e : v 0 = 0)
    (le : k ≤ 3 := by decide) : v ∈ R A b := by
  have hc' : Hom A (1+k) (c A*v) 0 := by simpa using (hc A).prod h
  have hs : Hom A (k+1) (A v) 0 := by simpa using h.step
  exact ⟨inW h hb e (by omega),inW hc' hb (by simp [e]) (by omega),
    inW hs hb (ha 0 v (by intro j hj; exact False.elim (Nat.not_lt_zero _ (show j.val < 0 from hj)))) (by omega)⟩

lemma yr (ha : Explicit A) (hb : Eight A b) : y A ∈ R A b := inR (hy A) ha hb (y0 ha)
lemma cyr (ha : Explicit A) (hb : Eight A b) : c A*y A ∈ R A b := by
  have h : Hom A 3 (c A*y A) 0 := by simpa using (hc A).prod (hy A)
  exact inR h ha hb (by simp [c0 ha])
lemma ayr (ha : Explicit A) (hb : Eight A b) : A (y A) ∈ R A b := by
  have h : Hom A 3 (A (y A)) 0 := by simpa using (hy A).step
  exact inR h ha hb (ha 0 _ (by intro j hj; exact False.elim (Nat.not_lt_zero _ (show j.val < 0 from hj))))
lemma zr (ha : Explicit A) (hb : Eight A b) : z A ∈ R A b :=
  inR (hz A) ha hb (by simp [z,c0 ha,ha 0 (c A^2) (by intro j hj; exact False.elim (Nat.not_lt_zero _ (show j.val < 0 from hj)))])
lemma qw (ha : Explicit A) (hb : Eight A b) : q A ∈ W A b :=
  inW (hq A) hb (by simp [q,c0 ha,ha 0 (c A^3) (by intro j hj; exact False.elim (Nat.not_lt_zero _ (show j.val < 0 from hj)))])
lemma yyw (ha : Explicit A) (hb : Eight A b) : y A*y A ∈ W A b := by
  have h : Hom A 4 (y A*y A) 0 := by simpa using (hy A).prod (hy A)
  exact inW h hb (by simp [y0 ha])


lemma small (ha : Explicit A) (hb : Eight A b) (bd : finrank K (E A 4) ≤ 8) :
    finrank K (W A b) ≤ 3 := by
  have sp := Direct.splitRank ha hb.seven
  have ne : test3 A b (rad A) ≠ 0 := by
    change b (c A^3*rad A) ≠ 0
    have hh (i : ℕ) : c A ^ 3 * c A ^ i = c A ^ (3+i) := (pow_add _ _ _).symm
    norm_num [rad,mul_sub,mul_add,mul_smul_comm,hh,← pow_succ,hb.mom 4,hb.mom 5,hb.mom 6,hb.mom 7]
  have drop := cutDrop _ (radw ha hb.seven) ne
  unfold W
  omega

lemma notStable (ha : Explicit A) (hb : Eight A b) (small : finrank K (W A b) ≤ 3)
    (stable : ∀ v ∈ R A b, c A*v ∈ R A b) : False := by
  let S := R A b
  let T := W A b
  have st : ∀ v ∈ S, c A*v ∈ S := stable
  have inc : S ≤ T := rwle
  have nc : c A ∉ S := by
    intro e
    have hh := (wdata (inc e)).2.2.1
    rw [hb.seven.c1] at hh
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
    have ny : y A ∉ (⊥ : Space K n) := by simpa using ynz ha hb.seven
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
    have := poly3 ha hb.seven 0 (-x) 1 0 (by simpa [p,sub_eq_add_neg,add_comm] using (show _ ∈ RK79.W A b from (inc e).1))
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

lemma rdim (ha : Explicit A) (hb : Eight A b) (small : finrank K (W A b) ≤ 3) :
    finrank K (R A b) ≤ 2 := by
  by_contra! e
  have h : R A b = W A b := Submodule.eq_of_le_of_finrank_le rwle (by omega)
  apply notStable ha hb small
  intro v hv
  rw [h]
  exact (rdata hv).2.1


structure Thin (A : Op K n) (b : Wt K n) : Prop where
  ex : Explicit A
  ord : Eight A b
  bd : finrank K (E A 6) ≤ 10

lemma Thin.five (h : Thin A b) : finrank K (E A 5) ≤ 9 := by
  by_contra! he
  exact strict8 h.ex h.ord (Submodule.eq_of_le_of_finrank_le (emono _ (by decide)) (h.bd.trans he))

lemma Thin.four (h : Thin A b) : finrank K (E A 4) ≤ 8 := by
  by_contra! he
  exact strict h.ex h.ord.seven (Submodule.eq_of_le_of_finrank_le (emono _ (by decide)) (h.five.trans he))

lemma Thin.w (h : Thin A b) : finrank K (W A b) ≤ 3 := small h.ex h.ord h.four
lemma Thin.rbd (h : Thin A b) : finrank K (R A b) ≤ 2 := rdim h.ex h.ord h.w
lemma Thin.y (h : Thin A b) : RK79.y A ∈ R A b := yr h.ex h.ord
lemma Thin.cy (h : Thin A b) : c A * RK79.y A ∈ R A b := cyr h.ex h.ord
lemma Thin.nz (h : Thin A b) : RK79.y A ≠ 0 := ynz h.ex h.ord.seven

lemma Thin.basis (h : Thin A b) (hv : v ∈ R A b) (hn : v ∉ line (RK79.y A))
    (hu : u ∈ R A b) : ∃ a d : K, u = a • RK79.y A + d • v := by
  obtain ⟨d,hd⟩ := extract (lineLe h.y) hv hn (by rw [lineRank h.nz]; exact h.rbd) hu
  obtain ⟨a,ha⟩ := inLine.mp hd
  exact ⟨a,d,sub_eq_iff_eq_add.mp ha⟩

lemma Thin.third (h : Thin A b) (hv : v ∈ R A b) (hn : v ∉ line (RK79.y A))
    (hu : u ∈ W A b) : ∃ a d e : K, u = a • RK79.y A + d • v + e • (c A*v) := by
  have nn : c A*v ∉ R A b := by
    intro he
    apply notStable h.ex h.ord h.w
    intro f hf
    obtain ⟨a,d,rfl⟩ := h.basis hv hn hf
    rw [mul_add,mul_smul_comm,mul_smul_comm]
    exact add_mem (smul_mem _ _ h.cy) (smul_mem _ _ he)
  have ll := dimUp (lineLe h.y) hv hn
  rw [lineRank h.nz] at ll
  obtain ⟨e,he⟩ := extract rwle (rdata hv).2.1 nn (h.w.trans (by omega)) hu
  obtain ⟨a,d,eq⟩ := h.basis hv hn he
  exact ⟨a,d,e,sub_eq_iff_eq_add.mp eq⟩

lemma Thin.quad (h : Thin A b) (m : Multi A) (hu : u ∈ W A b) :
    ∃ a d e : K, ∀ i, u i = (a+d*c A i+e*c A i^2)*RK79.y A i := by
  obtain ⟨a,d,e,rfl⟩ := h.third h.cy m hu
  exact ⟨a,d,e,by intro i;simp;ring⟩

lemma Thin.zero (h : Thin A b) (m : Multi A) (hi : RK79.y A i = 0)
    (hu : u ∈ W A b) : u i = 0 := by
  obtain ⟨_,_,_,he⟩ := h.quad m hu
  rw [he,hi,mul_zero]

lemma Thin.int2 (h : Thin A b) (m : Multi A) (hi : RK79.y A i = 0) :
    A (c A ^ 2) i = c A i ^ 3 / 3 := by
  have e := h.zero m hi (rwle (zr h.ex h.ord))
  simp only [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply] at e
  linear_combination e
lemma Thin.int3 (h : Thin A b) (m : Multi A) (hi : RK79.y A i = 0) :
    A (c A ^ 3) i = c A i ^ 4 / 4 := by
  have e := h.zero m hi (qw h.ex h.ord)
  simp only [q,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply] at e
  linear_combination e

lemma Thin.gapA (h : Thin A b) (m : Multi A) (hi : RK79.y A i = 0)
    (a l k : K) : A (gap A a l k) i = Jval a l k (c A i) := by
  have hz := h.zero m hi (rdata h.cy).2.2
  simp only [gap,Jval,map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,int1 hi,h.int2 m hi,h.int3 m hi,hz]
  ring
end RK79.Order8

