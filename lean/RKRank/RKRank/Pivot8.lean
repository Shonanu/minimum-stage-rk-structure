module
public import RKRank.Split8

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

def tail (A : Op K n) (m : ℕ) (i : Fin n) : Space K n where
  carrier := {v | v ∈ E A m ∧ ∀ j, j ≤ i → v j = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,h⟩ ⟨hv,k⟩
    exact ⟨add_mem hu hv,fun j hj => by simp [h j hj,k j hj]⟩
  smul_mem' := by
    rintro a u ⟨hu,h⟩
    exact ⟨smul_mem _ a hu,fun j hj => by simp [h j hj]⟩

lemma through {m : ℕ} (h : u ∈ tail A m i) : ∀ j, j ≤ i → u j = 0 := h.2
lemma tmem {m : ℕ} (h : u ∈ tail A m i) : u ∈ E A m := h.1
lemma tstep {m : ℕ} (ha : Explicit A) (h : u ∈ E A m) (p : Before i u) :
    A u ∈ tail A (m+1) i :=
  ⟨Estep h,fun j hj => ha j u (fun k hk => p k (hk.trans_le hj))⟩
lemma tprod {m : ℕ} (h : u ∈ tail A m i) : c A*u ∈ tail A (m+1) i :=
  ⟨Eprod (tmem h),fun j hj => by simp [through h j hj]⟩
lemma tnext {m : ℕ} (h : u ∈ E A m) (p : Before i u) :
    nxt A (c A i) u ∈ tail A (m+1) i := by
  refine ⟨nxtMem _ h,fun j hj => ?_⟩
  rcases hj.eq_or_lt with rfl|lt
  · simp [nxtVal]
  · simp [nxtVal,p j lt]

lemma later {m : ℕ} (lt : i < j) (p : Before j u) (hu : u i = 0 → u ∈ E A m) :
    u ∈ tail A m i := ⟨hu (p i lt),fun k hk => p k (hk.trans_lt lt)⟩

lemma shrink {m : ℕ} (lt : i < j) (hu : u ∈ tail A m i) (nz : u j ≠ 0) :
    finrank K (tail A m j) + 1 ≤ finrank K (tail A m i) :=
  dimUp (fun _ h => ⟨tmem h,fun k hk => through h k (hk.trans lt.le)⟩)
    hu (fun h => nz (through h _ le_rfl))

def hank (A : Op K n) (b : Wt K n) (u : V K n) :=
  b u * b (c A^2*u) - b (c A*u)^2

lemma alone {S : Space K n} (bd : finrank K S ≤ 1) (hu : u ∈ S) (nu : u ≠ 0)
    (hv : v ∈ S) : ∃ a : K, v = a • u := by
  have h := Submodule.eq_of_le_of_finrank_le (lineLe hu) (by rwa [lineRank nu])
  exact inLine.mp (h.symm ▸ hv : v ∈ line u)

lemma tests {S : Space K n} (bd : finrank K S ≤ 2) (b f : Wt K n)
    (hu : u ∈ S) (hv : v ∈ S) (ne : b u*f v - b v*f u ≠ 0)
    {w : V K n} (hw : w ∈ S) (bw : b w = 0) (fw : f w = 0) : w = 0 := by
  by_cases h : b u = 0
  · have nn : b v ≠ 0 := by intro e; simp [h,e] at ne
    exact RK79.Single.twoTests bd b f hv hu nn
      (fun e => ne (by linear_combination -e)) hw bw fw
  exact RK79.Single.twoTests bd b f hu hv h ne hw bw fw

def comm (A : Op K n) (u : V K n) := c A*A u - A (c A*u) - A (A u)

lemma comm0 (hb : Eight A b) (h : u ∈ E A 4) :
    b (comm A u) = 0 ∧ b (c A*comm A u) = 0 := by
  have h5 := emono A (by decide : 4 ≤ 5) h
  have h6 := emono A (by decide : 4 ≤ 6) h
  have e : c A*(c A*u) = c A^2*u := by ring
  have e' : c A^2*(c A*u) = c A^3*u := by ring
  have e'' : c A*(c A*A u) = c A^2*A u := by ring
  constructor
  · rw [comm,map_sub,map_sub,hb.d0 (Estep h5),hb.d0 (Eprod h5),hb.d1 h5,hb.d0 h6,e]
    ring
  · rw [comm,mul_sub,mul_sub,map_sub,map_sub,hb.d1 (Estep h),hb.d1 (Eprod h),
      e'',e',hb.d2 h,hb.d0 h6]
    ring

lemma pivotH (ha : Explicit A) (hb : Eight A b) (h : u ∈ E A 4) (p : Before i u)
    (d5 : finrank K (tail A 5 i) ≤ 1) (d6 : finrank K (tail A 6 i) ≤ 2)
    (nn : nxt A (c A i) u ≠ 0) (na : A u ≠ 0) :
    hank A b (A u) = 0 ∧ hank A b (nxt A (c A i) u) = 0 := by
  have am := tstep ha h p
  obtain ⟨a,eq⟩ := alone d5 am na (tnext h p)
  have hz : hank A b (A u) = 0 := by
    by_contra ne
    have mm : comm A u ∈ tail A 6 i := by
      have t : c A*u ∈ E A 5 := Eprod h
      have cp : Before i (c A*u) := fun j hj => by simp [p j hj]
      have ap : Before i (A u) := fun j hj => through am j hj.le
      exact sub_mem (sub_mem (tprod am) (tstep ha t cp)) (tstep ha (Estep h) ap)
    let f := diff A b 0
    have fe (v : V K n) : f v = b (c A*v) := by simp [f,diff_val]
    have nn' : b (A u)*f (c A*A u) - b (c A*A u)*f (A u) ≠ 0 := by
      rw [fe,fe,← mul_assoc,← sq,← sq]
      exact ne
    have az : comm A u = 0 :=
      tests d6 b f ⟨emono A (by decide : 5 ≤ 6) (tmem am),through am⟩
        (tprod am) nn' mm (comm0 hb h).1 (by rw [fe,(comm0 hb h).2])
    obtain ⟨j,jp,jn⟩ := leading na
    have ec : c A*u = a • A u + c A i • u := sub_eq_iff_eq_add.mp eq
    have z := congrFun az j
    simp only [comm,ec,map_add,map_smul,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul,ha j _ jp,Pi.zero_apply] at z
    have ji : c A j = c A i := by apply mul_right_cancel₀ jn; linear_combination z
    have aj := congrFun eq j
    have an : a ≠ 0 := by intro e; simp [e] at eq; contradiction
    simp [nxtVal,ji,an,jn] at aj
  refine ⟨hz,?_⟩
  rw [eq]
  simp only [hank,mul_smul_comm,map_smul,smul_eq_mul] at hz ⊢
  linear_combination a^2*hz

lemma lastH (ha : Explicit A) (hb : Eight A b) (h : u ∈ E A 4) (p : Before i u)
    (d5 : finrank K (tail A 5 i) ≤ 1) (d6 : finrank K (tail A 6 i) ≤ 2) :
    hank A b u * hank A b (A u) = 0 := by
  by_cases nn : nxt A (c A i) u = 0
  · have eq : c A*u = c A i • u := sub_eq_zero.mp nn
    rw [hank, sq (c A),mul_assoc,eq,mul_smul_comm,eq,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  by_cases na : A u = 0
  · simp [na,hank]
  rw [(pivotH ha hb h p d5 d6 nn na).1,mul_zero]
end RK79.Order8
