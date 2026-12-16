module
public import RKRank.Five

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

lemma Tri.noLast {e f g x y z p q r a : K} (tr : Tri e f g x y z p q r)
    (fe : f ≠ e) (ge : g ≠ e) (gf : g ≠ f) (nx : x ≠ 0) (ny : y ≠ 0 ∨ z ≠ 0)
    (ep : p = 0) (eq : q = a*(f-e)*y) (er : r = a*(g-e)*z)
    (alt : q = 0 ∨ r = 0) : False := by
  have clash (u : K) (n : u ≠ e) (h : (1-e)*x = 0) {v : K} (nv : v ≠ 0)
      (k : (1-u)*v = 0) : False :=
    n ((sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right nv)).symm.trans
       (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right nx)))
  by_cases na : a = 0
  · have zq : q = 0 := by simp [eq,na]
    have zr : r = 0 := by simp [er,na]
    have he := tr.allZero ep zq zr fe ge
    rcases ny with n|n
    · exact clash f fe he n (tr.rotate.allZero zq zr ep gf fe.symm)
    · exact clash g ge he n (tr.rotate.rotate.allZero zr ep zq ge.symm gf.symm)
  rcases alt with h|h
  · have zy := (mul_eq_zero.mp (eq.symm.trans h)).resolve_left (mul_ne_zero na (sub_ne_zero.mpr fe))
    obtain ⟨he,hg⟩ := tr.rotate.swap.two zy h ep ge
    exact clash g ge he (ny.resolve_left (not_not.mpr zy)) hg
  · have zz := (mul_eq_zero.mp (er.symm.trans h)).resolve_left (mul_ne_zero na (sub_ne_zero.mpr ge))
    obtain ⟨he,hf⟩ := tr.rotate.rotate.two zz h ep fe
    exact clash f fe he (ny.resolve_right (not_not.mpr zz)) hf

namespace Full
variable {a l k : K} {s t : Fin n} (h : Full A b a l k i j s t)
include h

lemma fiveImpossible (many : Rich A (early A j) 5) : False := by
  let v := nxt A (c A i) (gap A a l k)
  have ev : v ∈ E A 4 := nxtMem _ (gapMem _ _ _ _)
  have nv : v ≠ 0 := by
    intro z
    have hh : nxt A 0 v ≠ 0 := h.wide 0
    simp [z,nxt] at hh
  obtain ⟨r,pr,nr⟩ := leading nv
  have c5 := (h.costLast many ev h.lastVector nr 5 le_rfl).trans h.toThin.five
  have c6 := (h.costLast many ev h.lastVector nr 6 (by decide)).trans h.bd
  have d5 : finrank K (tail A 5 r) ≤ 1 := by omega
  have nw : nxt A (c A r) v ≠ 0 := h.wide _
  obtain ⟨α,ae⟩ := alone d5 (tnext ev pr) nw (tstep h.ex ev pr)
  have hz : hank A b (A v) = 0 := by
    by_cases n : A v = 0
    · simp [hank,n]
    exact (pivotH h.ex h.ord ev pr d5 (by omega) nw n).1
  have z0 : v 0 = 0 := h.lastVector 0 (lt_of_le_of_lt (Fin.zero_le _) h.lt)
  have zi : v i = 0 := h.lastVector i h.lt
  have val (x : Fin n) : v x = (c A x-c A i)*(c A x*gate A a l k x) := by
    unfold v
    rw [nxtVal,← gateGap,Pi.mul_apply]
  have off (x : Fin n) (nx : v x ≠ 0) : Off A x := by
    rw [val] at nx
    exact ⟨h.toShape.on (right_ne_zero_of_mul (right_ne_zero_of_mul nx)),
      left_ne_zero_of_mul (right_ne_zero_of_mul nx)⟩
  have nodes (x : Fin n) (nx : v x ≠ 0) :
      c A x = c A j ∨ c A x = c A s ∨ c A x = c A t :=
    (h.cover _ (off x nx)).resolve_left (fun e => nx (by simp [val,e]))
  have cv := h.cc (emono A (by decide : 4 ≤ 5) ev)
  have same (x y : Fin n) (nx : v x ≠ 0) (oy : Off A y) (e : c A x = c A y) :
      v y ≠ 0 := by
    rw [← cv x y e (by simp [(off x nx).1,oy.1])]
    exact nx
  have other : (c A j ≠ c A r ∧ v j ≠ 0) ∨ (c A s ≠ c A r ∧ v s ≠ 0) ∨
      (c A t ≠ c A r ∧ v t ≠ 0) := by
    obtain ⟨x,_,nx⟩ := leading nw
    rw [nxtVal] at nx
    have ux := right_ne_zero_of_mul nx
    have ne := sub_ne_zero.mp (left_ne_zero_of_mul nx)
    rcases nodes x ux with e|e|e
    · exact Or.inl ⟨e ▸ ne,same _ _ ux h.e e⟩
    · exact Or.inr (Or.inl ⟨e ▸ ne,same _ _ ux h.f e⟩)
    · exact Or.inr (Or.inr ⟨e ▸ ne,same _ _ ux h.g e⟩)
  have av (x : Fin n) : A v x = α*((c A x-c A r)*v x) := by
    rw [ae,Pi.smul_apply,smul_eq_mul,nxtVal]
  have av0 : A v 0 = 0 := by simp [av,z0]
  have avi : A v i = 0 := by simp [av,zi]
  have tr := h.tri ev z0 zi av0 avi
  have eq (x : Fin n) : wt A b x*A v x = α*(c A x-c A r)*(wt A b x*v x) := by rw [av];ring
  rw [h.whank (h.cc (Estep ev)) av0 avi] at hz
  obtain ⟨nj,ns,nt⟩ := h.nonzero
  rcases nodes r nr with e|e|e
  · have z : wt A b j*A v j = 0 := by rw [eq,e];ring
    have yz : v s ≠ 0 ∨ v t ≠ 0 := by rw [e] at other; tauto
    apply tr.noLast (a:=α) h.fe h.ge h.gf (mul_ne_zero nj (same _ _ nr h.e e))
      (yz.imp (mul_ne_zero ns) (mul_ne_zero nt)) z (by rw [eq,e]) (by rw [eq,e])
    simpa only [z,mul_zero,zero_mul,zero_add,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
      sub_eq_zero,h.gf.symm,false_or] using hz
  · have z : wt A b s*A v s = 0 := by rw [eq,e];ring
    have yz : v t ≠ 0 ∨ v j ≠ 0 := by rw [e] at other; tauto
    apply tr.rotate.noLast (a:=α) h.gf h.fe.symm h.ge.symm (mul_ne_zero ns (same _ _ nr h.f e))
      (yz.imp (mul_ne_zero nt) (mul_ne_zero nj)) z (by rw [eq,e]) (by rw [eq,e])
    apply Or.symm
    simpa only [z,mul_zero,zero_mul,zero_add,add_zero,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
      sub_eq_zero,h.ge.symm,false_or] using hz
  · have z : wt A b t*A v t = 0 := by rw [eq,e];ring
    have yz : v j ≠ 0 ∨ v s ≠ 0 := by rw [e] at other; tauto
    apply tr.rotate.rotate.noLast (a:=α) h.ge.symm h.gf.symm h.fe (mul_ne_zero nt (same _ _ nr h.g e))
      (yz.imp (mul_ne_zero nj) (mul_ne_zero ns)) z (by rw [eq,e]) (by rw [eq,e])
    simpa only [z,mul_zero,zero_mul,add_zero,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
      sub_eq_zero,h.fe.symm,false_or] using hz

end Full

theorem severalImpossible (h : Thin A b) (m : Multi A) : False := by
  obtain ⟨a,l,k,D⟩ := shape h m
  obtain ⟨i,j,s,t,R⟩ := D.rule
  have full : Full A b a l k i j s t :=
    ⟨D,R,richMono (earlyData D R.toTwo).1 (fun _ hx => hx.1)⟩
  by_cases many : Rich A (early A j) 5
  · exact full.fiveImpossible many
  exact full.fourImpossible many
end RK79.Order8
