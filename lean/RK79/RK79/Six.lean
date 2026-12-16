module

public import RK79.Exception
public import RK79.Quartic

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

namespace Single
variable {S : Single A b} {X T U : Fin n}

def quart (S : Single A b) (x t w : K) : RK79.V K n :=
  c A^3*S.g - (x+t+w) • (c A^2*S.g) + (x*t+x*w+t*w) • (c A*S.g) - (x*t*w) • S.g

lemma quartVal (S : Single A b) (x t w : K) (i : Fin n) :
    S.quart x t w i = (c A i-x)*(c A i-t)*(c A i-w)*S.g i := by
  simp [quart]; ring

lemma gm (S : Single A b) : S.g ∈ E A 2 := by simpa using S.mem 0 2 (by decide) le_rfl

lemma quartMem (S : Single A b) (x t w : K) : S.quart x t w ∈ E A 4 := by
  have e1 : c A*S.g ∈ E A 4 := emono _ (by decide : 3 ≤ 4) (Eprod S.gm)
  exact sub_mem (add_mem (sub_mem (S.mem 3 4 le_rfl (by decide))
    (smul_mem _ _ (S.mem 2 4 (by decide) (by decide)))) (smul_mem _ _ e1))
    (smul_mem _ _ (emono _ (by decide : 2 ≤ 4) S.gm))

lemma quartMoment (S : Single A b) (x t w : K) (m : ℕ) (le : m ≤ 2) :
    b (c A^m * S.quart x t w) = M x t w m := by
  have hs (r : ℕ) : c A^m*(c A^r*S.g) = c A^(m+r)*S.g := by rw [pow_add,mul_assoc]
  have hs' : c A^m*(c A*S.g) = c A^(m+1)*S.g := by rw [pow_succ,mul_assoc]
  simp only [quart,mul_sub,mul_add,mul_smul_comm,hs,hs',map_sub,map_add,map_smul,smul_eq_mul,
    S.mom (m+3) (by omega),S.mom (m+2) (by omega),S.mom (m+1) (by omega),S.mom m (by omega)]
  unfold M
  push_cast
  ring

lemma Third.nodes (H : Third S X T U) :
    P (c A T) = 0 ∧ c A X = c A T / 2 ∧ c A U = lastRoot (c A T) := by
  obtain ⟨p,tx,h⟩ := H.radau
  have xt : c A X = c A T / 2 := by linear_combination -tx/2
  have n := H.ux
  rw [xt] at h n
  exact ⟨p,xt,uniqueLast p n H.ut h⟩

def residual (S : Single A b) (x : K) : RK79.V K n :=
  (2*x) • S.err - ((3*x) • (c A*S.g)-(2:K) • (c A^2*S.g))

lemma resZero (S : Single A b) (x : K) (i : Fin n) :
    S.residual x i = 0 ↔ S.Regular x i := by
  unfold Regular
  simp only [residual,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul,sub_eq_zero]
  ring_nf

lemma resMem (S : Single A b) (x : K) : S.residual x ∈ E A 5 :=
  sub_mem (smul_mem _ _ (emono _ (by decide : 4 ≤ 5) (wele (rwle S.errR))))
    (sub_mem (smul_mem _ _ (emono _ (by decide : 3 ≤ 5) (Eprod S.gm)))
      (smul_mem _ _ (S.mem 2 5 (by decide) (by decide))))

def vanish (S : Single A b) (X T j U : Fin n) : Space K n :=
  cut (cut (cut (cut (cut (cut (E A 5) (pt 0)) (pt S.o)) (pt X)) (pt T)) (pt j)) (pt U)

lemma Third.six (H : Third S X T U) (jt : c A j = c A T) (ab : ¬ S.Regular (c A X) j) :
    finrank K (S.vanish X T j U) ≤ 2 := by
  let S1 := cut (E A 5) (pt 0)
  let S2 := cut S1 (pt S.o)
  let S3 := cut S2 (pt X)
  let S4 := cut S3 (pt T)
  let S5 := cut S4 (pt j)
  have a1 : finrank K S1+1 ≤ finrank K (E A 5) :=
    cutDrop _ ((hone A).mem (by decide)) one_ne_zero
  have a2 : finrank K S2+1 ≤ finrank K S1 :=
    cutDrop _ (show RK79.y A ∈ S1 from ⟨(hy A).mem (by decide),y0 S.ex⟩) S.yn
  have g0 : S.g 0 = 0 := by simp [g,y0 S.ex,c0 S.ex]
  have a3 : finrank K S3+1 ≤ finrank K S2 :=
    cutDrop _ (show S.g ∈ S2 from ⟨⟨emono _ (by decide : 2 ≤ 5) S.gm,g0⟩,S.go⟩) H.xg
  have a4 : finrank K S4+1 ≤ finrank K S3 := by
    apply cutDrop (pt T) (u:=nxt A (c A X) S.g)
    · exact ⟨⟨⟨emono _ (by decide : 3 ≤ 5) (nxtMem _ S.gm),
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
      ⟨⟨⟨⟨S.resMem _,r0⟩,ro⟩,rx⟩,rt⟩) (fun e => ab ((S.resZero _ _).mp e))
  have a6 : finrank K (S.vanish X T j U)+1 ≤ finrank K S5 := by
    apply cutDrop (pt U) (u:=nxt A (c A T) (nxt A (c A X) S.g))
    · exact ⟨⟨⟨⟨⟨emono _ (by decide : 4 ≤ 5) (nxtMem _ (nxtMem _ S.gm)),
        by simp [LinearMap.mem_ker,pt_apply,nxtVal,g0]⟩,
        by simp [LinearMap.mem_ker,pt_apply,nxtVal,S.go]⟩,
        by simp [LinearMap.mem_ker,pt_apply,nxtVal]⟩,by simp [LinearMap.mem_ker,pt_apply,nxtVal]⟩,
        by simp [LinearMap.mem_ker,pt_apply,nxtVal,jt]⟩
    · simp [pt_apply,nxtVal,sub_ne_zero.mpr H.ux,sub_ne_zero.mpr H.ut,H.ug]
  have h := S.bd
  omega
end Single
end RK79
