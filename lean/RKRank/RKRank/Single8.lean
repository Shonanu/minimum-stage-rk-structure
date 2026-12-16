module

public import RKRank.Node8
public import RKRank.EndNode

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

lemma d3 (hb : Eight A b) (hu : u ∈ E A 3) :
    b (c A ^ 3 * A u) = (b u - b (c A ^ 4 * u)) / 4 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t,h,rfl⟩ := hv
    have ht := Hom.tree (A := A) t rfl
    rw [((hpow A 3).prod ht.step).eval8 hb (by omega), ht.eval8 hb (by omega),
      ((hpow A 4).prod ht).eval8 hb (by omega)]
    generalize t.w = m at h ⊢
    interval_cases m <;> norm_num <;> ring
  | zero => simp
  | add _ _ _ _ i j => simp only [map_add, mul_add,i,j]; ring
  | smul a _ _ i => simp only [map_smul, mul_smul_comm, smul_eq_mul, i]; ring


namespace Single
variable {S : Single A b} {X T U : Fin n}

def vanishM (S : Single A b) (X T j U : Fin n) (m : ℕ) : Space K n :=
  cut (cut (cut (cut (cut (cut (E A m) (pt 0)) (pt S.o)) (pt X)) (pt T)) (pt j)) (pt U)

lemma Third.sixM (m : ℕ) (hm : 5 ≤ m) (H : Third S X T U) (jt : c A j = c A T) (ab : ¬ S.Regular (c A X) j) :
    finrank K (S.vanishM X T j U m) + 6 ≤ finrank K (E A m) := by
  let S1 := cut (E A m) (pt 0)
  let S2 := cut S1 (pt S.o)
  let S3 := cut S2 (pt X)
  let S4 := cut S3 (pt T)
  let S5 := cut S4 (pt j)
  have a1 : finrank K S1+1 ≤ finrank K (E A m) :=
    cutDrop _ ((hone A).mem (by omega)) one_ne_zero
  have a2 : finrank K S2+1 ≤ finrank K S1 :=
    cutDrop _ (show RK79.y A ∈ S1 from ⟨(hy A).mem (by omega),y0 S.ex⟩) S.yn
  have g0 : S.g 0 = 0 := by simp [g,y0 S.ex,c0 S.ex]
  have a3 : finrank K S3+1 ≤ finrank K S2 :=
    cutDrop _ (show S.g ∈ S2 from ⟨⟨emono _ (by omega : 2 ≤ m) S.gm,g0⟩,S.go⟩) H.xg
  have a4 : finrank K S4+1 ≤ finrank K S3 := by
    apply cutDrop (pt T) (u:=nxt A (c A X) S.g)
    · exact ⟨⟨⟨emono _ (by omega : 3 ≤ m) (nxtMem _ S.gm),
        by simp [LinearMap.mem_ker,pt_apply,nxtVal,g0]⟩,
        by simp [LinearMap.mem_ker,pt_apply,nxtVal,S.go]⟩,by simp [LinearMap.mem_ker,pt_apply,nxtVal]⟩
    · simp [pt_apply,nxtVal,sub_ne_zero.mpr H.tx,H.tg]
  have a5 : finrank K S5+1 ≤ finrank K S4 := by
    have r0 := (S.resZero (c A X) 0).mpr (H.toPair.reg (Fin.zero_le _))
    have ro : S.residual (c A X) S.o = 0 := by simp [residual,S.go,S.errO]
    have rx : S.residual (c A X) X = 0 := by
      rw [resZero];unfold Regular; rw [S.errFirst H.pre]; ring
    have rt := (S.resZero (c A X) T).mpr (H.toPair.reg le_rfl)
    exact cutDrop (pt j) (show S.residual (c A X) ∈ S4 from
      ⟨⟨⟨⟨emono _ hm (S.resMem _),r0⟩,ro⟩,rx⟩,rt⟩) (fun e => ab ((S.resZero _ _).mp e))
  have a6 : finrank K (S.vanishM X T j U m)+1 ≤ finrank K S5 := by
    apply cutDrop (pt U) (u:=nxt A (c A T) (nxt A (c A X) S.g))
    · exact ⟨⟨⟨⟨⟨emono _ (by omega : 4 ≤ m) (nxtMem _ (nxtMem _ S.gm)),
        by simp [LinearMap.mem_ker,pt_apply,nxtVal,g0]⟩,
        by simp [LinearMap.mem_ker,pt_apply,nxtVal,S.go]⟩,
        by simp [LinearMap.mem_ker,pt_apply,nxtVal]⟩,by simp [LinearMap.mem_ker,pt_apply,nxtVal]⟩,
        by simp [LinearMap.mem_ker,pt_apply,nxtVal,jt]⟩
    · simp [pt_apply,nxtVal,sub_ne_zero.mpr H.ux,sub_ne_zero.mpr H.ut,H.ug]
  omega

lemma Third.costTail (H : Third S X T U) (m : ℕ) (hm : 5 ≤ m) :
    finrank K (tail A m U) + 6 ≤ finrank K (E A m) := by
  obtain ⟨j,lj,jt,ab,_⟩ := H.exceptional
  have leO : S.o ≤ U := le_of_not_gt fun h => H.ug (S.gpre U h)
  have leX : X ≤ U := le_of_not_gt fun h => H.ug (H.pre U h)
  have leT : T ≤ U := le_of_not_gt fun h => H.ux (H.early U h H.ug)
  have inc : tail A m U ≤ S.vanishM X T j U m := by
    intro v hv
    have z := through hv
    exact ⟨⟨⟨⟨⟨⟨tmem hv,z 0 (Fin.zero_le _)⟩,z _ leO⟩,z _ leX⟩,z _ leT⟩,z _ lj.le⟩,z _ le_rfl⟩
  exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono inc) _) (H.sixM m hm jt ab)

def N (S : Single A b) (x : K) :=
  c A^2*S.g - (3*x) • (c A*S.g) + (2*x^2) • S.g

lemma nval (S : Single A b) (x : K) (i : Fin n) :
    S.N x i = (c A i-x)*(c A i-2*x)*S.g i := by simp [N]; ring

lemma nmem (S : Single A b) (x : K) : S.N x ∈ E A 3 :=
  add_mem (sub_mem (S.mem 2 3 le_rfl (by decide)) (smul_mem _ _ (Eprod S.gm)))
    (smul_mem _ _ (emono _ (by decide : 2 ≤ 3) S.gm))

def N0 (x k : K) := 1/(k+4)-3*x/(k+3)+2*x^2/(k+2)

lemma nm (S : Single A b) (x : K) (k : ℕ) (le : k ≤ 4 := by decide) :
    b (c A^k * S.N x) = N0 x k := by
  have ms (m : ℕ) (hm : m ≤ 6) : b (c A^m * S.g) = 1/((m:K)+2) := by
    rw [S.shift,map_add,map_smul,S.ord.mom (m+1) (by omega),(wdata (rwle S.toThin.y)).2.2.1]
    simp only [smul_zero,add_zero,Nat.cast_add,Nat.cast_one]
    rw [add_assoc,one_add_one_eq_two]
  simp only [N,mul_add,mul_sub,mul_smul_comm,← mul_assoc,← pow_add,← pow_succ,
    map_add,map_sub,map_smul,smul_eq_mul,ms (k+2) (by omega),ms (k+1) (by omega),ms k (by omega)]
  unfold N0
  push_cast
  ring

lemma um (S : Single A b) (x w : K) (k : ℕ) (le : k ≤ 3 := by decide) :
    b (c A^k * nxt A w (S.N x)) = U0 x w k := by
  rw [nxt,mul_sub,mul_smul_comm,← mul_assoc,← pow_succ,map_sub,map_smul,smul_eq_mul,
    S.nm x (k+1) (by omega),S.nm x k (by omega)]
  unfold N0 U0
  push_cast
  ring

lemma vm (S : Single A b) (x : K) (k : ℕ) (le : k ≤ 3 := by decide) :
    b (c A^k * A (S.N x)) = V0 x k := by
  have h := S.nmem x
  have a := S.nm x 0
  have d := S.nm x 1
  rw [pow_zero,one_mul] at a
  rw [pow_one] at d
  interval_cases k
  · rw [pow_zero,one_mul,S.ord.d0 (emono _ (by decide : 3 ≤ 6) h),a,d]
    norm_num [N0,V0]; ring
  · rw [pow_one,S.ord.d1 (emono _ (by decide : 3 ≤ 5) h),a,S.nm x 2]
    norm_num [N0,V0]; ring
  · rw [S.ord.d2 (emono _ (by decide : 3 ≤ 4) h),a,S.nm x 3]
    norm_num [N0,V0]; ring
  · rw [d3 S.ord h,a,S.nm x 4]
    norm_num [N0,V0]; ring

theorem impossible (S : Single A b) : False := by
  obtain ⟨X,T,L⟩ := getPair S
  obtain ⟨U,H⟩ := getThird L
  obtain ⟨_,_,_,_,tx⟩ := H.exceptional
  let x := c A X
  let w := c A U
  have pre : Before U (S.N x) := by
    intro i hi
    by_cases gi : S.g i = 0
    · simp [nval,gi]
    rcases H.early3 i hi gi with e|e
    · simp [nval,e,x]
    · simp [nval,e,tx,x]
  have d5 := H.costTail 5 le_rfl
  have d6 := H.costTail 6 (by decide)
  have bd := S.bd
  have bf := S.toThin.five
  apply endNode S.ex S.ord L.xn (S.nmem x) pre (show c A U = w from rfl) (by omega) (by omega)
  · unfold Order8.mom U3
    exact Prod.ext (by simpa using S.um x w 0) (Prod.ext (by simpa using S.um x w 1)
      (by simpa using S.um x w 2))
  · simpa using S.um x w 3
  · unfold Order8.mom V3
    exact Prod.ext (by simpa using S.vm x 0) (Prod.ext (by simpa using S.vm x 1)
      (by simpa using S.vm x 2))
  · simpa using S.vm x 3
end Single
end RK79.Order8
