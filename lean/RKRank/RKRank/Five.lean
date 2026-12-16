module
public import RKRank.Tri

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

namespace Full
variable (h : Full A b a l k i j s t)
include h

lemma gateI (many : Rich A (early A j) 5) : gate A a l k i ≠ 0 := by
  intro hn
  have pre : Before j (gap A a l k) := by
    intro r hr
    rw [← gateGap,Pi.mul_apply]
    by_cases yr : y A r = 0
    · by_cases cr : c A r = 0
      · simp [cr]
      have eq := h.toShape.gcc r i (h.mid _ hr ⟨yr,cr⟩) (by simp [yr,h.d.1])
      rw [eq,hn,mul_zero]
    rw [h.toShape.off yr,mul_zero]
  have hw : A (gap A a l k) - prim A a l k ∈ W A b := by
    rw [gapCub];exact cubW h.toThin _ _ _ _ _
  obtain ⟨p,q,r,e⟩ := h.toThin.quad h.multi hw
  have poly (u : Fin n) (hu : early A j u) :
      p*k + (p*l+q*k)*c A u + (p*a+q*l+r*k+k/2)*c A u^2 +
      (q*a+r*l+l/3)*c A u^3 + (r*a+a/4)*c A u^4 = 0 := by
    have z := e u
    rw [Pi.sub_apply,primVal,h.toShape.act u hu.1,h.ex u _ (fun x hx => pre x (hx.trans hu.2))] at z
    unfold Jval Kval at z
    linear_combination -z
  obtain ⟨x,hx,y',⟨hy',yx⟩,z,⟨⟨hz,zx⟩,zy⟩,u,⟨⟨⟨hu,ux⟩,uy⟩,uz⟩,
    v,⟨⟨⟨⟨hv,vx⟩,vy⟩,vz⟩,vu⟩,_⟩ := many
  obtain ⟨p0,q0,r0,l0,a0⟩ := coeff5 yx zx zy ux uy uz vx vy vz vu
    (poly _ hx) (poly _ hy') (poly _ hz) (poly _ hu) (poly _ hv)
  have kn := h.toShape.kNZ
  have pp := (mul_eq_zero.mp p0).resolve_right kn
  have qq : q = 0 := by simpa [pp,kn] using q0
  have rr : r = -1/2 := by
    apply mul_right_cancel₀ kn
    rw [pp,qq] at r0
    linear_combination r0
  have ll : l = 0 := by rw [qq,rr] at l0;linear_combination -6*l0
  have aa : a = 0 := by rw [rr] at a0;linear_combination -4*a0
  simp [gateVal,h.d.1,Kval,ll,aa,kn] at hn

lemma beforeJ (many : Rich A (early A j) 5) (m : ℕ) (hm : 5 ≤ m) :
    finrank K (mask (E A m) (fun r => r < j)) + 7 ≤ finrank K (E A m) := by
  have jp : 0 < j := lt_of_le_of_lt (Fin.zero_le _) h.lt
  have r : Rich A (fun x => gate A a l k x ≠ 0 ∧ x < j) 2 := by
    rw [Rich]
    refine ⟨0,⟨h.toShape.gate0,jp⟩,?_⟩
    rw [c0 h.ex]
    exact ⟨i,⟨⟨h.gateI many,h.lt⟩,h.d.2⟩,trivial⟩
  have cost := twoMasks many (fun _ _ => one_ne_zero)
    (powersE ((hone A).mem le_rfl) (by omega : 0+5 ≤ m+1)) r (fun _ hx => hx.1)
    (powersE (gateMem A a l k) (by omega : 2+2 ≤ m+1)) (fun _ hx => h.toShape.off hx.1)
  have inc : mask (E A m) (fun r => r < j) ≤
      mask (mask (E A m) (early A j)) (fun x => gate A a l k x ≠ 0 ∧ x < j) :=
    fun _ hv => ⟨⟨hv.1,fun _ e => hv.2 _ e.2⟩,fun _ e => hv.2 _ e.2⟩
  exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono inc) _) cost

lemma wide (r : K) : nxt A r (nxt A (c A i) (gap A a l k)) ≠ 0 := by
  have h4 := h.toShape.fourSupport (fun _ hv => h.cc hv)
  intro he
  have only (u : Fin n) (hu : gate A a l k u ≠ 0) :
      c A u = r ∨ c A u = c A i ∨ c A u = 0 := by
    have e := congrFun he u
    simpa [nxtVal,← gateGap,hu,sub_eq_zero] using e
  obtain ⟨x,hx,y',⟨hy',yx⟩,z,⟨⟨hz,zx⟩,zy⟩,u,⟨⟨⟨hu,ux⟩,uy⟩,uz⟩,_⟩ := h4
  have x0 := only x hx
  have y0' := only y' hy'
  have z0 := only z hz
  have u0 := only u hu
  grind only

lemma lastVector :
    Before j (nxt A (c A i) (gap A a l k)) := by
  intro r hr
  rw [nxtVal,← gateGap,Pi.mul_apply]
  by_cases yr : y A r = 0
  · by_cases cr : c A r = 0
    · simp [cr]
    rw [h.mid r hr ⟨yr,cr⟩,sub_self,zero_mul]
  rw [h.toShape.off yr,mul_zero,mul_zero]

lemma costLast (many : Rich A (early A j) 5) (mv : v ∈ E A 4) (p : Before j v)
    {r : Fin n} (nr : v r ≠ 0) (m : ℕ) (hm : 5 ≤ m) :
    finrank K (tail A m r) + 8 ≤ finrank K (E A m) := by
  have jr : j ≤ r := le_of_not_gt (fun l => nr (p _ l))
  have inc : tail A m r ≤ mask (E A m) (fun x => x < j) :=
    fun _ hu => ⟨tmem hu,fun x hx => through hu x (hx.le.trans jr)⟩
  have d := dimUp inc (show v ∈ mask (E A m) (fun x => x < j) from
    ⟨emono _ (by omega : 4 ≤ m) mv,p⟩) (fun hv => nr (through hv r le_rfl))
  have := h.beforeJ many m hm
  omega
end Full
end RK79.Order8
