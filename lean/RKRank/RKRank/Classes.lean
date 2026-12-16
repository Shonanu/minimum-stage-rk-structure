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

/-- At least k distinct nodes on a predicate. -/
def Rich (A : Op K n) : (Fin n → Prop) → ℕ → Prop
  | _, 0 => True
  | p, k+1 => ∃ i, p i ∧ Rich A (fun j => p j ∧ c A j ≠ c A i) k

def Powers (A : Op K n) (S : Space K n) (v : V K n) (k : ℕ) :=
  ∀ j, j < k → c A^j*v ∈ S

def mask (S : Space K n) (p : Fin n → Prop) : Space K n where
  carrier := {u | u ∈ S ∧ ∀ i, p i → u i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨h,e⟩ ⟨h',e'⟩
    exact ⟨add_mem h h',fun i hi => by simp [e i hi,e' i hi]⟩
  smul_mem' := by
    rintro a u ⟨h,e⟩
    exact ⟨smul_mem _ _ h,fun i hi => by simp [e i hi]⟩

variable {k : ℕ} {p q' : Fin n → Prop} {S : Space K n}

lemma richMono (h : Rich A p k) (le : ∀ i, p i → q' i) : Rich A q' k := by
  induction k generalizing p q' with
  | zero => trivial
  | succ k ih =>
    obtain ⟨i,e,t⟩ := h
    exact ⟨i,le i e,ih t (fun j hj => ⟨le j hj.1,hj.2⟩)⟩

lemma powerCost (h : Rich A p k) (nz : ∀ i, p i → v i ≠ 0) (pw : Powers A S v k) :
    finrank K (mask S p) + k ≤ finrank K S := by
  induction k generalizing p S v with
  | zero => exact Submodule.finrank_mono (show mask S p ≤ S from fun _ h => h.1)
  | succ k ih =>
    obtain ⟨i,e,t⟩ := h
    have mv : v ∈ S := by simpa using pw 0 (Nat.zero_lt_succ _)
    have d := cutDrop (pt i) mv (nz i e)
    have pn : Powers A (cut S (pt i)) (nxt A (c A i) v) k := by
      intro j hj
      refine ⟨?_,show (c A^j*nxt A (c A i) v) i = 0 by simp [nxtVal]⟩
      rw [nxt,mul_sub,mul_smul_comm,← mul_assoc,← pow_succ]
      exact sub_mem (pw _ (by omega)) (smul_mem _ _ (pw _ (by omega)))
    have l := ih (v:=nxt A (c A i) v) t (fun j hj => by
      rw [nxtVal]; exact mul_ne_zero (sub_ne_zero.mpr hj.2) (nz _ hj.1)) pn
    have inc : mask S p ≤ mask (cut S (pt i)) (fun j => p j ∧ c A j ≠ c A i) :=
      fun _ h => ⟨⟨h.1,h.2 i e⟩,fun j hj => h.2 j hj.1⟩
    have := Submodule.finrank_mono inc
    omega

lemma doubleCost (h : Rich A p k) (nz : ∀ i, p i → v i ≠ 0) (pw : Powers A S v k)
    {l : ℕ} (g : Rich A q' l) (nu : ∀ i, q' i → u i ≠ 0) (pu : Powers A S u l)
    (off : ∀ i, p i → u i = 0) : k+l ≤ finrank K S := by
  have a := powerCost h nz pw
  have pm : Powers A (mask S p) u l :=
    fun j hj => ⟨pu j hj,fun i hi => by simp [off i hi]⟩
  have d := powerCost g nu pm
  omega

lemma powerE {m : ℕ} (h : v ∈ E A m) (r : ℕ) : c A^r*v ∈ E A (m+r) := by
  induction r with
  | zero => simpa
  | succ r ih => rw [pow_succ',mul_assoc,← Nat.add_assoc]; exact Eprod ih

lemma powersE {m l : ℕ} (h : v ∈ E A m) (le : m+k ≤ l+1) : Powers A (E A l) v k :=
  fun j hj => emono _ (by omega : m+j ≤ l) (powerE h j)

def CC (A : Op K n) (v : V K n) :=
  ∀ i j, c A i = c A j → (y A i = 0 ↔ y A j = 0) → v i = v j

lemma forceCC (bd : finrank K S ≤ k) (cost : ∀ D : Space K n,
    (∀ v ∈ S, CC A v → v ∈ D) → k ≤ finrank K D)
    (hv : v ∈ S) : CC A v := by
  intro i j e z
  let L : Wt K n := pt i - pt j
  by_contra ne
  have d := cutDrop L hv (by simpa [L,pt_apply,sub_eq_zero] using ne)
  have l := cost (cut S L) (fun u hu cu => ⟨hu,show u i - u j = 0 from sub_eq_zero.mpr (cu i j e z)⟩)
  omega

lemma powersCC {D : Space K n} (hu : Powers A S u k) (cc : CC A u) (inc : ∀ v ∈ S, CC A v → v ∈ D) :
    Powers A D u k :=
  fun j hj => inc _ (hu j hj) (fun i l e z => by simp [e,cc i l e z])

/-- Interpolate on the defect support, eliminating one node at a time. -/
lemma annihilate (few : ¬ Rich A (fun i => v i ≠ 0) (k+1))
    (same : ∀ i j, v i ≠ 0 → v j ≠ 0 → c A i = c A j → v i = v j ∧ u i = u j)
    (off : ∀ i, v i = 0 → u i = 0)
    (mom : ∀ j, j < k → b (c A^j*v) = 0) : b u = 0 := by
  induction k generalizing v u with
  | zero =>
    have eq : u = 0 := funext fun i => off i (by by_contra h; exact few ⟨i,h,trivial⟩)
    rw [eq,map_zero]
  | succ k ih =>
    by_cases h : v = 0
    · rw [show u = 0 from funext fun i => off i (by simp [h]),map_zero]
    obtain ⟨i,_,ni⟩ := leading h
    let w := nxt A (c A i) v
    let z := u - (u i/v i) • v
    have nf : ¬ Rich A (fun l => w l ≠ 0) (k+1) := by
      intro t
      apply few
      refine ⟨i,ni,richMono t ?_⟩
      intro j hj
      simp [w,nxtVal,sub_eq_zero] at hj
      exact ⟨hj.2,hj.1⟩
    have zz : b z = 0 := by
      apply ih nf
      · intro j l nj nl e
        have sj : v j ≠ 0 := fun hz => nj (by simp [w,nxtVal,hz])
        have sl : v l ≠ 0 := fun hz => nl (by simp [w,nxtVal,hz])
        obtain ⟨a,d⟩ := same _ _ sj sl e
        simp [w,nxtVal,z,e,a,d]
      · intro j hj
        by_cases nj : v j = 0
        · simp [z,nj,off j nj]
        have e : c A j = c A i := by simpa [w,nxtVal,nj,sub_eq_zero] using hj
        obtain ⟨a,d⟩ := same _ _ nj ni e
        simp [z,a,d,ni]
      · intro j hj
        simp only [w,nxt,mul_sub,mul_smul_comm,← mul_assoc,← pow_succ,map_sub,map_smul,
          mom (j+1) (by omega),mom j (by omega),smul_zero,sub_zero]
    have bv : b v = 0 := by simpa using mom 0 (by omega)
    simpa [z,bv] using zz
end RK79.Order8
