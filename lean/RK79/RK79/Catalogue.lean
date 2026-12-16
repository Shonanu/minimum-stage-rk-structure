module

public import RK79.Basic

@[expose] public section

/-! A finite presentation of the order conditions.
Insertion at a root only permutes branches. Its comparison key is not used
as an equality test. All deduplication uses structural equality of trees. -/
namespace RK79
namespace Tree

deriving instance DecidableEq for Tree

def key : Tree → ℕ
| leaf => 0
| up t => 2 * 4^t.w + 2*t.key
| join t u => t.key * 4^u.w + u.key

def ins (a : Tree) : Tree → Tree
| join t u => if a.key ≤ t.key then join a (join t u) else join t (ins a u)
| t => join a t

def merge : Tree → Tree → Tree
| leaf, b => b
| up t, b => ins (up t) b
| join t u, b => ins t (merge u b)

/-- The first argument bounds the recursion depth. The second argument counts edges. -/
def pool : ℕ → ℕ → List Tree
| 0, 0 => [leaf]
| 0, _+1 => []
| _+1, 0 => [leaf]
| n+1, k+1 =>
  ((pool n k).map (fun t => join (up t) leaf) ++
   (List.range k).flatMap fun i =>
    (pool n (i+1)).flatMap fun a => (pool n (k-i)).map (merge a)).eraseDups

def catalogue (m : ℕ) := (List.range (m+1)).flatMap fun k => pool k k

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem count37 : (catalogue 5).length = 37 := by decide +kernel
theorem count85 : (catalogue 6).length = 85 := by decide +kernel

theorem counts : (List.range 7).map (fun i => (pool i i).length) = [1,1,2,4,9,20,48] :=
  by decide +kernel

variable {K : Type} [Field K] {n : ℕ}

lemma ins_spec (A : Op K n) (a b : Tree) :
    (ins a b).w = a.w + b.w ∧ (ins a b).d = a.d * b.d ∧
    (ins a b).val A = a.val A * b.val A := by
  induction b with
  | leaf | up => exact ⟨rfl,rfl,rfl⟩
  | join t u _ ih =>
    rw [ins]
    split
    · exact ⟨rfl,rfl,rfl⟩
    · simp only [w, d, val, ih.1, ih.2.1, ih.2.2, add_left_comm t.w a.w,
        mul_left_comm t.d a.d, mul_left_comm (t.val A) (a.val A), and_self]

lemma merge_spec (A : Op K n) (a b : Tree) :
    (merge a b).w = a.w + b.w ∧ (merge a b).d = a.d * b.d ∧
    (merge a b).val A = a.val A * b.val A := by
  induction a with
  | leaf => simp [merge,w,d,val]
  | up t => exact ins_spec A _ _
  | join t u _ ih =>
    have h := ins_spec A t (merge u b)
    rw [merge]
    simp only [h.1,h.2.1,h.2.2,w,d,val,ih.1,ih.2.1,ih.2.2,add_assoc,mul_assoc,and_self]

lemma zero_spec (A : Op K n) (t : Tree) (h : t.w = 0) : t.d = 1 ∧ t.val A = 1 := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | up t => simp [w] at h
  | join t u i j =>
    simp [w] at h
    simp [d,val,(i h.1).1,(i h.1).2,(j h.2).1,(j h.2).2]

lemma weight {f k : ℕ} {t : Tree} (ht : t ∈ pool f k) : t.w = k := by
  induction f generalizing k t with
  | zero =>
    cases k with
    | zero => simp [pool] at ht; rw [ht]; rfl
    | succ => simp [pool] at ht
  | succ n ih =>
    cases k with
    | zero => simp [pool] at ht; rw [ht]; rfl
    | succ k =>
      simp only [pool,List.mem_eraseDups,List.mem_append,List.mem_map,List.mem_flatMap,
        List.mem_range] at ht
      rcases ht with ⟨a,ha,rfl⟩ | ⟨i,hi,a,ha,b,hb,rfl⟩
      · simp [w,ih ha]
      · rw [(merge_spec (0 : Op ℚ 0) a b).1,ih ha,ih hb];omega

lemma represent (A : Op K n) (t : Tree) {f : ℕ} (h : t.w ≤ f) :
    ∃ u ∈ pool f t.w, u.d = t.d ∧ u.val A = t.val A := by
  induction t generalizing f with
  | leaf =>
    refine ⟨leaf,?_,rfl,rfl⟩
    cases f <;> simp [pool,w]
  | up t ih =>
    cases f with
    | zero => simp [w] at h
    | succ f =>
      obtain ⟨u,hu,du,vu⟩ := ih (f := f) (by simpa [w] using h)
      refine ⟨join (up u) leaf,?_,?_,?_⟩
      · rw [w,pool,List.mem_eraseDups,List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨u,hu,rfl⟩)
      · simp [d,du,weight hu]
      · simp [val,vu]
  | join t u it iu =>
    rw [w] at h ⊢
    by_cases z : t.w = 0
    · obtain ⟨dt,vt⟩ := zero_spec A t z
      simpa [z,d,val,dt,vt] using (iu (f := f) (by omega))
    by_cases z' : u.w = 0
    · obtain ⟨du,vu⟩ := zero_spec A u z'
      simpa [z',d,val,du,vu] using (it (f := f) (by omega))
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨a,ha,da,va⟩ := it (f := f) (by omega)
      obtain ⟨b,hb,db,vb⟩ := iu (f := f) (by omega)
      obtain ⟨_,dm,vm⟩ := merge_spec A a b
      refine ⟨merge a b,?_,by rw [dm,da,db,d],by rw [vm,va,vb,val]⟩
      rw [show t.w + u.w = (t.w + u.w - 1) + 1 by omega,pool,
        List.mem_eraseDups,List.mem_append]
      refine Or.inr (List.mem_flatMap.mpr ⟨t.w-1,List.mem_range.mpr (by omega),?_⟩)
      rw [show t.w - 1 + 1 = t.w by omega]
      exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr
        ⟨b,by rwa [show t.w + u.w - 1 - (t.w - 1) = u.w by omega],rfl⟩⟩

lemma bound {t : Tree} {m : ℕ} (ht : t ∈ catalogue m) : t.w ≤ m := by
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp ht
  rw [weight h]
  exact Nat.le_of_lt_succ (List.mem_range.mp hk)

lemma complete (A : Op K n) (t : Tree) {m : ℕ} (ht : t.w ≤ m) :
    ∃ u ∈ catalogue m, u.density = t.density ∧ u.val A = t.val A := by
  obtain ⟨u,hu,du,vu⟩ := represent A t le_rfl
  exact ⟨u,List.mem_flatMap.mpr ⟨t.w,List.mem_range.mpr (Nat.lt_succ_of_le ht),hu⟩,
    by simp [density,du,weight hu],vu⟩
end Tree

open RK79.Tree Submodule
variable {K : Type} [Field K] {n : ℕ}

def Conditions85 (A : Op K n) (b : Wt K n) : Prop :=
  ∀ t ∈ catalogue 6, b (t.val A) = (t.density : K)⁻¹

theorem conditions_iff {A : Op K n} {b : Wt K n} : Conditions85 A b ↔ Seven A b := by
  constructor
  · intro h t ht
    obtain ⟨u,hu,du,vu⟩ := complete A t ht
    rw [← du,← vu]; exact h u hu
  · exact fun h t ht => h t (bound ht)

noncomputable def columns (A : Op K n) (m : ℕ) (j : Fin (catalogue m).length) :=
  ((catalogue m).get j).val A

theorem span_columns (A : Op K n) (m : ℕ) :
    span K (Set.range (columns A m)) = E A m := by
  unfold E
  congr 1
  ext v
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,bound (List.get_mem _ j),rfl⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨u,hu,_,vu⟩ := complete A t ht
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
    exact ⟨j,vu⟩

end RK79
