module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Rooted trees written using root grafting and merging of roots.
The representation need not be unique. The weight counts edges, so the
order is one greater. Every definition below is over a characteristic-zero field. -/
noncomputable section
set_option linter.unusedSectionVars false
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

abbrev V (K : Type) (n : ℕ) := Fin n → K
abbrev Op (K : Type) [Field K] (n : ℕ) := V K n →ₗ[K] V K n
abbrev Wt (K : Type) [Field K] (n : ℕ) := V K n →ₗ[K] K
abbrev Space (K : Type) [Field K] (n : ℕ) := Submodule K (V K n)
inductive Tree
| leaf
| up (t : Tree)
| join (t u : Tree)

def Tree.w : Tree → ℕ
| leaf => 0
| up t => t.w + 1
| join t u => t.w + u.w

def Tree.val (A : Op K n) : Tree → V K n
| leaf => 1
| up t => A (t.val A)
| join t u => t.val A * u.val A

/-- Product of subtree sizes, excluding the root. -/
def Tree.d : Tree → ℕ
| leaf => 1
| up t => t.d * (t.w + 1)
| join t u => t.d * u.d

def Tree.density (t : Tree) : ℕ := t.d * (t.w + 1)

def Explicit (A : Op K n) : Prop :=
  ∀ i (v : V K n), (∀ j, j < i → v j = 0) → A v i = 0

def Seven (A : Op K n) (b : Wt K n) : Prop :=
  ∀ t : Tree, t.w ≤ 6 → b (t.val A) = (t.density : K)⁻¹

def E (A : Op K n) (m : ℕ) : Space K n :=
  span K {x | ∃ t : Tree, t.w ≤ m ∧ t.val A = x}

def c (A : Op K n) := A 1
def y (A : Op K n) := A (c A) - (1/2:K) • (c A)^2
def z (A : Op K n) := A (c A^2) - (1/3:K) • (c A)^3
def q (A : Op K n) := A (c A^3) - (1/4:K) • (c A)^4
def P (x : K) := 4-30*x+60*x^2-35*x^3
def rad (A : Op K n) : V K n :=
  (4:K) • c A - (30:K) • c A^2 + (60:K) • c A^3 - (35:K) • c A^4

variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {k l : ℕ}

/-- Linear combinations of trees of a common weight. The second component
is the coefficient of X^k for the continuous iterated integral. -/
inductive Hom (A : Op K n) (k : ℕ) : V K n → K → Prop
| tree (t : Tree) (eq : t.w = k) : Hom A k (t.val A) (t.d : K)⁻¹
| plus {u v : V K n} {r s : K} : Hom A k u r → Hom A k v s → Hom A k (u+v) (r+s)
| scale (a : K) {u : V K n} {r : K} : Hom A k u r → Hom A k (a • u) (a*r)

lemma Hom.mem (h : Hom A k u r) (le : k ≤ l) : u ∈ E A l := by
  induction h with
  | tree t eq => exact subset_span ⟨t,eq ▸ le,rfl⟩
  | plus _ _ ih1 ih2 => exact add_mem ih1 ih2
  | scale a _ ih => exact Submodule.smul_mem _ a ih

lemma Hom.eval (h : Hom A k u r) (hb : Seven A b) (le : k ≤ 6) :
    b u = r / (k + 1 : K) := by
  induction h with
  | tree t eq =>
    rw [hb t (by omega), Tree.density, eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_inv, div_eq_mul_inv]
  | plus _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_div]
  | scale a _ ih => rw [map_smul, smul_eq_mul, ih, mul_div_assoc]

lemma Hom.step (h : Hom A k u r) : Hom A (k+1) (A u) (r / (k+1:K)) := by
  induction h with
  | tree t eq =>
    have ht := Hom.tree (A := A) (k := k+1) (.up t) (by simp [Tree.w,eq])
    simpa [Tree.val, Tree.d, eq, div_eq_mul_inv, mul_inv, mul_comm] using ht
  | plus _ _ ih1 ih2 => rw [map_add, add_div]; exact ih1.plus ih2
  | scale a _ ih => rw [map_smul, mul_div_assoc]; exact ih.scale a

lemma Hom.prod (h : Hom A k u r) (g : Hom A l v s) :
    Hom A (k+l) (u*v) (r*s) := by
  induction h with
  | tree t he =>
    induction g with
    | tree a ha =>
      have ht := Hom.tree (A := A) (k := k+l) (.join t a) (by simp [Tree.w,he,ha])
      simpa [Tree.d, Tree.val, mul_inv, mul_comm] using ht
    | plus _ _ ih1 ih2 => rw [mul_add, mul_add]; exact ih1.plus ih2
    | scale a _ ih => rw [mul_smul_comm, mul_left_comm]; exact ih.scale a
  | plus _ _ ih1 ih2 => rw [add_mul, add_mul]; exact ih1.plus ih2
  | scale a _ ih => rw [smul_mul_assoc, mul_assoc]; exact ih.scale a

lemma Hom.minus (h : Hom A k u r) (g : Hom A k v s) :
    Hom A k (u-v) (r-s) := by
  simpa [sub_eq_add_neg] using h.plus (g.scale (-1))

lemma hone (A : Op K n) : Hom A 0 1 1 := by
  simpa [Tree.val, Tree.d] using (Hom.tree (A := A) (k := 0) .leaf rfl)

lemma hc (A : Op K n) : Hom A 1 (c A) 1 := by
  simpa [c] using (hone A).step

lemma hpow (A : Op K n) (m : ℕ) : Hom A m (c A^m) 1 := by
  induction m with
  | zero => simpa using hone A
  | succ m ih => simpa [pow_succ] using ih.prod (hc A)

lemma hy (A : Op K n) : Hom A 2 (y A) 0 := by
  have h := (hc A).step.minus ((hpow A 2).scale (1/2))
  norm_num at h
  exact h

lemma hz (A : Op K n) : Hom A 3 (z A) 0 := by
  have h := (hpow A 2).step.minus ((hpow A 3).scale (1/3))
  norm_num at h
  exact h

lemma hq (A : Op K n) : Hom A 4 (q A) 0 := by
  have h := (hpow A 3).step.minus ((hpow A 4).scale (1/4))
  norm_num at h
  exact h

lemma Seven.mom (hb : Seven A b) (m : ℕ) (le : m ≤ 6 := by decide) :
    b (c A^m) = 1 / (m+1:K) := (hpow A m).eval hb le

lemma emono (A : Op K n) (h : k ≤ l) : E A k ≤ E A l :=
  span_mono (by rintro _ ⟨t,ht,rfl⟩; exact ⟨t,ht.trans h,rfl⟩)

lemma Estep (hu : u ∈ E A k) : A u ∈ E A (k+1) := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t,h,rfl⟩ := hv
    exact subset_span ⟨.up t, Nat.succ_le_succ h, rfl⟩
  | zero => simp
  | add _ _ _ _ i j => rw [map_add]; exact add_mem i j
  | smul a _ _ i => rw [map_smul]; exact Submodule.smul_mem _ a i

lemma Eprod (hu : u ∈ E A k) : c A * u ∈ E A (k+1) := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t,h,rfl⟩ := hv
    exact subset_span ⟨.join (.up .leaf) t, by simp [Tree.w]; omega, rfl⟩
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add]; exact add_mem i j
  | smul a _ _ i => rw [mul_smul_comm]; exact Submodule.smul_mem _ a i

lemma Seven.d0 (hb : Seven A b) (hu : u ∈ E A 5) : b (A u) = b u - b (c A * u) := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t,h,rfl⟩ := hv
    have ht := Hom.tree (A := A) t rfl
    rw [ht.step.eval hb (by omega), ht.eval hb (by omega), ((hc A).prod ht).eval hb (by omega)]
    generalize t.w = m at h ⊢
    interval_cases m <;> norm_num <;> ring
  | zero => simp
  | add _ _ _ _ i j => simp only [map_add, mul_add,i,j]; ring
  | smul a _ _ i => simp only [map_smul, mul_smul_comm, smul_eq_mul, i]; ring

lemma Seven.d1 (hb : Seven A b) (hu : u ∈ E A 4) :
    b (c A * A u) = (b u - b (c A ^ 2 * u)) / 2 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t,h,rfl⟩ := hv
    have ht := Hom.tree (A := A) t rfl
    rw [((hc A).prod ht.step).eval hb (by omega), ht.eval hb (by omega),
      ((hpow A 2).prod ht).eval hb (by omega)]
    generalize t.w = m at h ⊢
    interval_cases m <;> norm_num <;> ring
  | zero => simp
  | add _ _ _ _ i j => simp only [map_add, mul_add,i,j]; ring
  | smul a _ _ i => simp only [map_smul, mul_smul_comm, smul_eq_mul, i]; ring
end RK79
