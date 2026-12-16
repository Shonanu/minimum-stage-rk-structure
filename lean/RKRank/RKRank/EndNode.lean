module
public import RKRank.Scalar8

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

lemma endNode (ha : Explicit A) (hb : Eight A b) {x w : K} (xn : x ≠ 0)
    {N : V K n} (hn : N ∈ E A 3) (pn : Before i N) (wi : c A i = w)
    (d5 : finrank K (tail A 5 i) ≤ 3) (d6 : finrank K (tail A 6 i) ≤ 4)
    (mu : mom A b (nxt A w N) = U3 x w) (mu3 : b (c A^3*nxt A w N) = U0 x w 3)
    (mv : mom A b (A N) = V3 x) (mv3 : b (c A^3*A N) = V0 x 3) : False := by
  let U := nxt A w N
  let V := A N
  have eu : U ∈ E A 4 := nxtMem _ hn
  have ev : V ∈ E A 4 := Estep hn
  have tu : U ∈ tail A 4 i := by simpa only [U,wi] using tnext hn pn
  have tv : V ∈ tail A 4 i := tstep ha hn pn
  have u5 : U ∈ tail A 5 i := ⟨emono _ (by decide : 4 ≤ 5) eu,through tu⟩
  have v5 : V ∈ tail A 5 i := ⟨emono _ (by decide : 4 ≤ 5) ev,through tv⟩
  have pu : Before i U := fun j hj => through tu j hj.le
  have pv : Before i V := fun j hj => through tv j hj.le
  have ua := tstep ha eu pu
  have va := tstep ha ev pv
  have uc := tprod tu
  have vc := tprod tv
  change mom A b U = _ at mu
  change mom A b V = _ at mv
  have mua : mom A b (A U) = UA x w := by rw [momA hb eu,mu,show b (c A^3*U) = _ from mu3]; rfl
  have mva : mom A b (A V) = VA x := by rw [momA hb ev,mv,show b (c A^3*V) = _ from mv3]; rfl
  have muc : mom A b (c A*U) = UC x w := by rw [momC,mu,show b (c A^3*U) = _ from mu3]; rfl
  have mvc : mom A b (c A*V) = VC x := by rw [momC,mv,show b (c A^3*V) = _ from mv3]; rfl
  have rank : ¬ (det (mom A b V) (mom A b (A U)) (mom A b (A V)) = 0 ∧
      det (mom A b U) (mom A b V) (mom A b (A U)) = 0 ∧
      det (mom A b V) (mom A b (c A*U)) (mom A b (A U)) = 0) := by
    rw [mv,mua,mva,mu,muc]
    exact fun h => firstMinor xn h.1 h.2.1 h.2.2
  have un : U ≠ 0 := by intro e; apply rank; simp [e,det,mom]
  have vn : V ≠ 0 := by intro e; apply rank; simp [e,det,mom]
  have rel : c A*V - w • V - A U - A V = 0 := by
    let Z := c A*V - w • V - A U - A V
    have hz : Z ∈ tail A 5 i := sub_mem (sub_mem (sub_mem vc (smul_mem _ w v5)) ua) va
    have mz : mom A b Z = (0,0,0) := by
      have h : mom A b Z = ( (mom A b (c A*V)).1-w*(mom A b V).1-
          (mom A b (A U)).1-(mom A b (A V)).1,
          (mom A b (c A*V)).2.1-w*(mom A b V).2.1-(mom A b (A U)).2.1-(mom A b (A V)).2.1,
          (mom A b (c A*V)).2.2-w*(mom A b V).2.2-(mom A b (A U)).2.2-(mom A b (A V)).2.2) := by
        simp [mom,Z,mul_sub]
      rw [h,mvc,mv,mua,mva]
      simp only [VC,VA,UA,shiftM,col,V3,U3,U0,V0,Prod.mk.injEq]
      constructor
      · ring
      constructor <;> ring
    by_contra ne
    exact rank ⟨kernelDet d5 hz ne mz v5 ua va,kernelDet d5 hz ne mz u5 v5 ua,
      kernelDet d5 hz ne mz v5 uc ua⟩
  obtain ⟨j,pj,nj⟩ := leading un
  obtain ⟨k,pk,nk⟩ := leading vn
  have ij : i < j := lt_of_not_ge fun h => nj (through tu j h)
  have ik : i < k := lt_of_not_ge fun h => nk (through tv k h)
  have u6 : U ∈ tail A 6 i := ⟨emono _ (by decide : 4 ≤ 6) eu,through tu⟩
  have v6 : V ∈ tail A 6 i := ⟨emono _ (by decide : 4 ≤ 6) ev,through tv⟩
  rcases lt_trichotomy j k with lt|eq|lt
  · have a := shrink ij u5 nj
    have b' := shrink ij u6 nj
    have c' := shrink lt (later lt pk (fun _ => tmem v5)) nk
    have d := shrink lt (later lt pk (fun _ => tmem v6)) nk
    have dd : finrank K (tail A 5 k) ≤ 1 := by omega
    apply secondMinor xn
    · rw [← mv,← mvc,← mva]
      exact lastDet ha ev pk dd
    · rw [← mv,← mva]
      exact lastH ha hb ev pk dd (by omega)
  · subst k
    have e := congrFun rel j
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,ha j U pj,ha j V pk,
      Pi.zero_apply,sub_zero,← sub_mul] at e
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right nk)
    exact nj (by simp [U,nxtVal,eq])
  · have a := shrink ik v5 nk
    have b' := shrink ik v6 nk
    have u' := later lt pj (fun _ => tmem u5)
    have c' := shrink lt u' nj
    have d := shrink lt (later lt pj (fun _ => tmem u6)) nj
    have dd : finrank K (tail A 5 k) ≤ 2 := by omega
    have ua' := tstep ha eu (i:=k) (fun l hl => pj l (hl.trans lt))
    have va' := tstep ha ev pk
    apply thirdMinor (w:=w) xn
    · rw [← mu,← mua,← mva]
      exact smallDet dd u' ua' va'
    · rw [← muc,← mua,← mva]
      exact smallDet dd (tprod (later lt pj (fun _ => eu))) ua' va'
    · rw [← mu,← mua]
      exact lastH ha hb eu pj (by omega) (by omega)
end RK79.Order8

