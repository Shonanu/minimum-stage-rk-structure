module
public import RKRank.Pivot8

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

abbrev Triple (K : Type) := K × K × K
def det (u v w : Triple K) := u.1*(v.2.1*w.2.2-v.2.2*w.2.1) -
  u.2.1*(v.1*w.2.2-v.2.2*w.1) + u.2.2*(v.1*w.2.1-v.2.1*w.1)
def H (u : Triple K) := u.1*u.2.2-u.2.1^2
def mom (A : Op K n) (b : Wt K n) (v : V K n) : Triple K :=
  (b v,b (c A*v),b (c A^2*v))
def col (t : Triple K) (z : K) : Triple K :=
  (t.1-t.2.1,(t.1-t.2.2)/2,(t.1-z)/3)
def shiftM (t : Triple K) (z : K) : Triple K := (t.2.1,t.2.2,z)
lemma momA (hb : Eight A b) (h : u ∈ E A 4) :
    mom A b (A u) = col (mom A b u) (b (c A^3*u)) := by
  unfold mom col
  rw [hb.d0 (emono _ (by decide : 4 ≤ 6) h),hb.d1 (emono _ (by decide : 4 ≤ 5) h),hb.d2 h]
lemma momC (A : Op K n) (b : Wt K n) (v : V K n) :
    mom A b (c A*v) = shiftM (mom A b v) (b (c A^3*v)) := by
  simp only [mom,shiftM,← mul_assoc,← sq,← pow_succ]

lemma smallDet {S : Space K n} (bd : finrank K S ≤ 2) {w : V K n}
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) :
    det (mom A b u) (mom A b v) (mom A b w) = 0 := by
  by_cases nu : u = 0
  · simp [nu,det,mom]
  by_cases h : v ∈ line u
  · obtain ⟨a,rfl⟩ := inLine.mp h
    simp [det,mom]; ring
  obtain ⟨a,h⟩ := extract (lineLe hu) hv h (by rw [lineRank nu];exact bd) hw
  obtain ⟨d,e⟩ := inLine.mp h
  rw [sub_eq_iff_eq_add.mp e]
  simp [det,mom,mul_add]; ring

lemma kernelDet {S : Space K n} (bd : finrank K S ≤ 3) {w z : V K n}
    (hz : z ∈ S) (nz : z ≠ 0) (mz : mom A b z = (0,0,0))
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) :
    det (mom A b u) (mom A b v) (mom A b w) = 0 := by
  obtain ⟨i,_,ni⟩ := leading nz
  have dd := cutDrop (pt i) hz ni
  let k (u : V K n) := u - (u i/z i) • z
  have mm (u : V K n) (h : u ∈ S) : k u ∈ cut S (pt i) :=
    ⟨sub_mem h (smul_mem _ _ hz),by simp [LinearMap.mem_ker,k,pt_apply,ni]⟩
  have me (u : V K n) : mom A b (k u) = mom A b u := by
    simp only [mom,Prod.mk.injEq] at mz
    simp [mom,k,mul_sub,mz.1,mz.2.1,mz.2.2]
  simpa only [me] using smallDet (A:=A) (b:=b) (S:=cut S (pt i)) (by omega)
    (mm u hu) (mm v hv) (mm w hw)

lemma lastDet (ha : Explicit A) (h : u ∈ E A 4) (p : Before i u)
    (d5 : finrank K (tail A 5 i) ≤ 1) :
    det (mom A b u) (mom A b (c A*u)) (mom A b (A u)) = 0 := by
  by_cases e : A u = 0
  · simp [det,mom,e]
  obtain ⟨a,he⟩ := alone d5 (tstep ha h p) e (tnext h p)
  have ce : c A*u = a • A u + c A i • u := sub_eq_iff_eq_add.mp he
  rw [ce]
  simp only [det,mom,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul,ce]
  ring
end RK79.Order8
