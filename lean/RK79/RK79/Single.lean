module

public import RK79.Multi

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

/-- The first nonzero abscissa supports the entire C(2) defect.
Keep the pivot row, but make the new input zero there. -/
structure Single (A : Op K n) (b : Wt K n) extends Low A b where
  o : Fin n
  no : c A o ≠ 0
  prev : Before o (c A)
  eigen : c A * y A = c A o • y A

lemma toSingle (h : Low A b) (m : ¬ Multi A) : Nonempty (Single A b) := by
  have cn : c A ≠ 0 := by intro eq; have := h.ord.c1;rw [eq,map_zero] at this;norm_num at this
  obtain ⟨o,po,no⟩ := leading cn
  have yn : y A o ≠ 0 := by simp [y,h.ex o _ po,no]
  obtain ⟨a,ea⟩ := inLine.mp (not_not.mp m)
  have e : c A o = a := mul_right_cancel₀ yn (congrFun ea o)
  exact ⟨h,o,no,po,by rw [e,ea]⟩

namespace Single
variable (S : Single A b)

def g := c A + (2/c A S.o) • RK79.y A
def err := (1/2 : K) • (c A*S.g) - A S.g

lemma yn : RK79.y A S.o ≠ 0 := by simp [RK79.y,S.ex S.o _ S.prev,S.no]
lemma gpre : Before S.o S.g := by
  intro i hi
  simp [g,RK79.y,S.prev i hi,S.ex i _ (fun j hj => S.prev j (hj.trans hi))]
lemma go : S.g S.o = 0 := by
  simp only [g,RK79.y,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.pow_apply,smul_eq_mul,
    S.ex S.o _ S.prev]
  have := S.no
  field_simp
  ring
lemma errO : S.err S.o = 0 := by simp [err,S.go,S.ex S.o _ S.gpre]
lemma nzNode (i : Fin n) (hi : S.g i ≠ 0) : c A i ≠ 0 := by
  intro e
  have h := congrFun S.eigen i
  simp [e,S.no] at h
  simp [g,h,e] at hi
lemma shift (m : ℕ) : c A^m * S.g =
    c A^(m+1) + (c A S.o ^ m * (2/c A S.o)) • RK79.y A := by
  induction m with
  | zero => simp [g]
  | succ m ih =>
    rw [pow_succ' (c A) m,mul_assoc,ih,mul_add,mul_smul_comm,S.eigen,
        ← pow_succ',pow_succ (c A S.o),smul_smul]
    rw [show c A S.o^m*c A S.o*(2/c A S.o) = c A S.o^m*(2/c A S.o)*c A S.o by ring]

lemma mem (m M : ℕ) (h1 : m+1 ≤ M) (h2 : 2 ≤ M) : c A^m * S.g ∈ E A M := by
  rw [S.shift]
  exact add_mem ((hpow A _).mem h1) (smul_mem _ _ ((hy A).mem h2))

lemma mom (m : ℕ) (hm : m ≤ 5) : b (c A^m * S.g) = 1/((m:K)+2) := by
  rw [S.shift,map_add,map_smul,S.ord.mom (m+1) (by omega),(wdata (rwle S.toLow.y)).2.2.1]
  simp only [smul_zero,add_zero,Nat.cast_add,Nat.cast_one]
  rw [add_assoc,one_add_one_eq_two]

lemma mass : b S.g = 1/2 := by simpa using S.mom 0 (by decide)
lemma gn : S.g ≠ 0 := by intro e; have := S.mass;rw [e,map_zero] at this;norm_num at this

lemma errR : S.err ∈ R A b := by
  have he : S.err = -(2/c A S.o) • A (RK79.y A) := by
    have e : c A * S.g = c A^2 + (2:K) • RK79.y A := by
      unfold g
      rw [mul_add,mul_smul_comm,S.eigen,smul_smul,div_mul_cancel₀ _ S.no,← sq]
    rw [err,e,g,map_add,map_smul]
    conv_lhs =>
      lhs
      arg 2
      rhs
      rw [RK79.y]
    module
  rw [he]
  exact smul_mem _ _ (ayr S.ex S.ord)

lemma errFirst (hp : Before i S.g) :
    S.err i = c A i * S.g i / 2 := by
  simp only [err,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,S.ex i _ hp];ring

lemma errFree : S.err ∉ line (RK79.y A) := by
  intro h
  obtain ⟨p,hp⟩ := inLine.mp h
  have he := congrFun hp S.o
  rw [S.errO,Pi.smul_apply,smul_eq_mul] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_right S.yn
  obtain ⟨i,pre,hn⟩ := leading S.gn
  have e := S.errFirst pre
  rw [hp,hz,zero_smul,Pi.zero_apply] at e
  exact div_ne_zero (mul_ne_zero (S.nzNode i hn) hn) (by norm_num : (2:K) ≠ 0) e.symm

lemma rform (hu : u ∈ R A b) (hz : u S.o = 0) : ∃ d : K, u = d • S.err := by
  obtain ⟨a,d,he⟩ := S.toLow.basis S.errR S.errFree hu
  have az := congrFun he S.o
  simp [hz,S.errO,S.yn] at az
  exact ⟨d,by simpa [az] using he⟩

lemma wform (hu : u ∈ W A b) (hz : u S.o = 0) :
    ∃ p q : K, ∀ i, u i = (p+q*c A i)*S.err i := by
  obtain ⟨a,d,e,he⟩ := S.toLow.third S.errR S.errFree hu
  have az := congrFun he S.o
  simp [hz,S.errO,S.yn] at az
  exact ⟨d,e,fun i => by rw [he]; simp [az];ring⟩

lemma errpre : Before S.o S.err := by
  intro j hj
  simp [err,S.gpre j hj,S.ex j _ (fun k hk => S.gpre k (hk.trans hj))]

lemma eq1 (i : Fin n) : A S.g i = c A i * S.g i/2 - S.err i := by
  simp [err];ring

lemma eq2 : ∃ γ : K, ∀ i, A (c A*S.g) i = c A i^2*S.g i/3-γ*S.err i := by
  have hr : (1/3:K) • (c A^2*S.g) - A (c A*S.g) ∈ R A b := by
    rw [S.shift 2,show c A*S.g = c A^2+(c A S.o*(2/c A S.o)) • RK79.y A by simpa using S.shift 1]
    convert (R A b).sub_mem ((R A b).sub_mem
      ((R A b).smul_mem (c A S.o^2*(2/c A S.o)/3) S.toLow.y)
      (zr S.ex S.ord)) ((R A b).smul_mem (c A S.o*(2/c A S.o)) (ayr S.ex S.ord)) using 1
    unfold z;rw [map_add,map_smul];module
  have he := S.ex S.o (c A*S.g) (by intro j hj;simp [S.gpre j hj])
  obtain ⟨γ,e⟩ := S.rform hr (by simp [S.go,he])
  refine ⟨γ,fun i => ?_⟩
  have hi := congrFun e i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply] at hi
  linear_combination -hi

lemma eq3 : ∃ p q : K, ∀ i, A (c A^2*S.g) i = c A i^3*S.g i/4+(p+q*c A i)*S.err i := by
  have hr : A (c A^2*S.g) - (1/4:K) • (c A^3*S.g) ∈ W A b := by
    rw [S.shift 2,S.shift 3]
    convert (W A b).sub_mem ((W A b).add_mem (qw S.ex S.ord)
      ((W A b).smul_mem (c A S.o^2*(2/c A S.o)) (rwle (ayr S.ex S.ord))))
      ((W A b).smul_mem (c A S.o^3*(2/c A S.o)/4) (rwle S.toLow.y)) using 1
    unfold q;rw [map_add,map_smul];module
  have he := S.ex S.o (c A^2*S.g) (by intro j hj;simp [S.gpre j hj])
  obtain ⟨p,q,e⟩ := S.wform hr (by simp [S.go,he])
  refine ⟨p,q,fun i => ?_⟩
  have hi := e i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply] at hi
  linear_combination hi

lemma eq4 : ∃ p q : K, ∀ i, A S.err i = (p+q*c A i)*S.err i :=
  S.wform (rdata S.errR).2.2 (S.ex _ _ S.errpre)

lemma eq5 : ∃ p q : K, ∀ i, P (c A i)*S.g i = (p+q*c A i)*S.err i := by
  let r := (4:K) • S.g - (30:K) • (c A*S.g) + (60:K) • (c A^2*S.g) - (35:K) • (c A^3*S.g)
  have rv (i : Fin n) : r i = P (c A i)*S.g i := by dsimp [r];simp [P];ring
  have hr : r ∈ W A b := by
    unfold r
    rw [S.shift 2,S.shift 3,show c A*S.g = c A^2+(c A S.o*(2/c A S.o)) • RK79.y A by simpa using S.shift 1,g]
    convert (W A b).add_mem (radw S.ex S.ord)
      ((W A b).smul_mem (P (c A S.o)*(2/c A S.o)) (rwle S.toLow.y)) using 1
    unfold rad P;module
  obtain ⟨p,q,e⟩ := S.wform hr (by rw [rv,S.go,mul_zero])
  exact ⟨p,q,fun i => (rv i).symm.trans (e i)⟩

end Single
end RK79
