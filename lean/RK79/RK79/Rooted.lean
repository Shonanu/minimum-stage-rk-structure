module

public import RK79.Basic

/-! Comparison with the usual recursive definition [T₁, …, Tₖ].
Permuting a list of children leaves the numerical formulas unchanged. -/
@[expose] public section
noncomputable section
namespace RK79
variable {K : Type} [Field K] {n : ℕ}

inductive Rooted
| node (children : List Rooted)

namespace Rooted

def size : Rooted → ℕ
| node ts => 1 + (ts.map size).sum

def gamma : Rooted → ℕ
| node ts => (node ts).size * (ts.map gamma).prod

def psi (A : Op K n) : Rooted → V K n
| node ts => (ts.map (fun t => A (psi A t))).prod

end Rooted

def Tree.branches : Tree → List Rooted
| .leaf => []
| .up t => [.node t.branches]
| .join t u => t.branches ++ u.branches

lemma all_brackets (t : Rooted) : ∃ e : Tree, Rooted.node e.branches = t := by
  induction t using Rooted.rec (motive_2 := fun ts => ∃ e : Tree, e.branches = ts) with
  | node ts ih =>
    obtain ⟨e,rfl⟩ := ih
    exact ⟨e,rfl⟩
  | nil => exact ⟨.leaf,rfl⟩
  | cons r rs i j =>
    obtain ⟨e,rfl⟩ := i
    obtain ⟨f,rfl⟩ := j
    exact ⟨.join (.up e) f,rfl⟩

open Rooted

lemma Tree.formulas (A : Op K n) (e : Tree) :
    (e.branches.map size).sum = e.w ∧
    (e.branches.map gamma).prod = e.d ∧
    (node e.branches).psi A = e.val A := by
  induction e with
  | leaf => simp [branches,w,d,psi,val]
  | up t ih =>
    rw [psi] at ih
    simp [branches,size,gamma,psi,val,w,d,ih.1,ih.2.1,ih.2.2,add_comm,mul_comm]
  | join t u ih jh =>
    rw [psi] at ih jh
    simp [branches,psi,val,w,d,ih.1,ih.2.1,ih.2.2,jh.1,jh.2.1,jh.2.2]

lemma Tree.correspondence (A : Op K n) (e : Tree) :
    (node e.branches).size = e.w + 1 ∧
    (node e.branches).gamma = e.density ∧
    (node e.branches).psi A = e.val A := by
  obtain ⟨s,g,p⟩ := e.formulas A
  exact ⟨by rw [size,s,add_comm],by rw [gamma,size,s,g,Tree.density,add_comm,mul_comm],p⟩

theorem seven_iff_rooted {A : Op K n} {b : Wt K n} :
    Seven A b ↔ ∀ t : Rooted, t.size ≤ 7 → b (t.psi A) = (t.gamma : K)⁻¹ := by
  constructor
  · intro h t ht
    obtain ⟨e,rfl⟩ := all_brackets t
    obtain ⟨s,g,p⟩ := e.correspondence A
    rw [p,g];exact h e (by omega)
  · intro h t ht
    obtain ⟨s,g,p⟩ := t.correspondence A
    rw [← p,← g];exact h _ (by omega)

theorem E_eq_rooted (A : Op K n) (m : ℕ) :
    E A m = Submodule.span K {v | ∃ t : Rooted, t.size ≤ m+1 ∧ t.psi A = v} := by
  unfold E
  congr 1
  ext v
  constructor
  · rintro ⟨e,he,rfl⟩
    obtain ⟨s,_,p⟩ := e.correspondence A
    exact ⟨node e.branches,by omega,p⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨e,rfl⟩ := all_brackets t
    obtain ⟨s,_,p⟩ := e.correspondence A
    exact ⟨e,by omega,p.symm⟩

end RK79
