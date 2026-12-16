module

public import RKRank.Split7

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79.Direct
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

/-- The first nonzero abscissa supports the entire C(2) defect.
Keep the pivot row, but make the new input zero there. -/
structure Single (A : Op K n) (b : Wt K n) extends Small A b where
  o : Fin n
  no : c A o ≠ 0
  prev : Before o (c A)
  eigen : c A * y A = c A o • y A

lemma toSingle (h : Small A b) (m : ¬ Multi A) : Nonempty (Single A b) := by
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
  rw [S.shift,map_add,map_smul,S.ord.mom (m+1) (by omega),(wdata (rwle S.toSmall.y)).2.2.1]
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
  obtain ⟨a,d,he⟩ := S.toSmall.basis S.errR S.errFree hu
  have az := congrFun he S.o
  simp [hz,S.errO,S.yn] at az
  exact ⟨d,by simpa [az] using he⟩

lemma wform (hu : u ∈ W A b) (hz : u S.o = 0) :
    ∃ p q : K, ∀ i, u i = (p+q*c A i)*S.err i := by
  obtain ⟨a,d,e,he⟩ := S.toSmall.third S.errR S.errFree hu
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
      ((R A b).smul_mem (c A S.o^2*(2/c A S.o)/3) S.toSmall.y)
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
      ((W A b).smul_mem (c A S.o^3*(2/c A S.o)/4) (rwle S.toSmall.y)) using 1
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
      ((W A b).smul_mem (P (c A S.o)*(2/c A S.o)) (rwle S.toSmall.y)) using 1
    unfold rad P;module
  obtain ⟨p,q,e⟩ := S.wform hr (by rw [rv,S.go,mul_zero])
  exact ⟨p,q,fun i => (rv i).symm.trans (e i)⟩

end Single

namespace Single
variable {S : Single A b} {X T U : Fin n}

/-- The three Hankel columns for g are independent. -/
lemma extra (S : Single A b) (x t : K) :
    ∃ i, S.g i ≠ 0 ∧ c A i ≠ x ∧ c A i ≠ t := by
  by_contra! h
  have e (m : ℕ) :
      b (c A^(m+2)*S.g)-(x+t)*b (c A^(m+1)*S.g)+x*t*b (c A^m*S.g) = 0 := by
    rw [← smul_eq_mul (x+t),← smul_eq_mul (x*t),← map_smul,← map_smul,← map_sub,← map_add]
    apply (show ∀ r : V K n, r = 0 → b r = 0 from fun _ h => by rw [h,map_zero])
    ext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul,
      Pi.zero_apply,pow_add,pow_one]
    by_cases hn : S.g i = 0
    · simp [hn]
    by_cases hx : c A i = x
    · rw [hx];ring
    rw [h i hn hx];ring
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e' : b (c A * S.g) = 1/3 := by have a := S.mom 1 (by decide); norm_num at a; exact a
  norm_num [e',S.mom 0 (by decide),S.mom 1 (by decide),S.mom 2 (by decide),
    S.mom 3 (by decide),S.mom 4 (by decide),S.mass] at e0 e1 e2
  apply one_ne_zero (α:=K)
  linear_combination 180*e0-720*e1+600*e2

structure Pair (S : Single A b) (X T : Fin n) : Prop where
  xg : S.g X ≠ 0
  tg : S.g T ≠ 0
  tx : c A T ≠ c A X
  pre : Before X S.g
  early : ∀ j, j < T → S.g j ≠ 0 → c A j = c A X

lemma getPair (S : Single A b) : ∃ X T, Pair S X T := by
  obtain ⟨X,pre,xg⟩ := leading S.gn
  obtain ⟨j,hj,he,_⟩ := S.extra (c A X) 0
  obtain ⟨T,⟨tg,tx⟩,pt⟩ := first (p:=fun i => S.g i ≠ 0 ∧ c A i ≠ c A X) ⟨j,hj,he⟩
  exact ⟨X,T,xg,tg,tx,pre,fun i hi hg => Classical.byContradiction (fun hn => pt i hi ⟨hg,hn⟩)⟩

def Regular (S : Single A b) (x : K) (i : Fin n) : Prop :=
  2*x*S.err i = c A i*S.g i*(3*x-2*c A i)

lemma Pair.xn (L : Pair S X T) : c A X ≠ 0 := S.nzNode _ L.xg
lemma Pair.tn (L : Pair S X T) : c A T ≠ 0 := S.nzNode _ L.tg

lemma Pair.eq2' (L : Pair S X T) (i : Fin n) :
    A (c A*S.g) i = c A i^2*S.g i/3 - 2*c A X/3*S.err i := by
  obtain ⟨γ,h⟩ := S.eq2
  have e := h X
  rw [S.ex X _ (by intro j hj; simp [L.pre j hj]),S.errFirst L.pre] at e
  have g : γ = 2*c A X/3 := by
    apply mul_left_cancel₀ (mul_ne_zero L.xn L.xg)
    linear_combination 2*e
  rw [h,g]

lemma Pair.reg (L : Pair S X T) (hi : i ≤ T) : S.Regular (c A X) i := by
  have q : A (c A*S.g) i = A (c A X • S.g) i := S.ex.eq_at (by
    intro j hj
    by_cases hn : S.g j = 0
    · simp [hn]
    · simp [L.early j (hj.trans_le hi) hn])
  rw [L.eq2',map_smul,Pi.smul_apply,smul_eq_mul,S.eq1] at q
  unfold Regular
  linear_combination 6*q

def den (x t : K) := 3*x-2*t

lemma Pair.tValues (L : Pair S X T) :
    A (c A ^ 2*S.g) T = (c A X)^2*A S.g T ∧
    A S.err T = c A X/2*A S.g T := by
  constructor
  · have e : A (c A ^ 2*S.g) T = A ((c A X)^2 • S.g) T := S.ex.eq_at (by
      intro j hj
      by_cases hn : S.g j = 0
      · simp [hn]
      · simp [L.early j hj hn])
    rwa [map_smul,Pi.smul_apply,smul_eq_mul] at e
  · have e : A S.err T = A ((c A X/2) • S.g) T := S.ex.eq_at (by
      intro j hj
      have r := L.reg hj.le
      unfold Regular at r
      rw [Pi.smul_apply,smul_eq_mul]
      apply mul_left_cancel₀ (mul_ne_zero (show (2:K) ≠ 0 by norm_num) L.xn)
      by_cases hn : S.g j = 0
      · rw [hn] at r ⊢;linear_combination r
      · rw [L.early j hj hn] at r;linear_combination r)
    rwa [map_smul,Pi.smul_apply,smul_eq_mul] at e

lemma solveSlope {x t G Z p q : K} (tn : t ≠ 0)
    (tx : t ≠ x) (ng : G ≠ 0)
    (z : 2*x*Z = t*G*(3*x-2*t))
    (h : (p+q*t)*Z = x/2*(t*G/2-Z)) (p0 : p+q*x = 0) :
    den x t * q = x := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr tx) tn) ng)
  unfold den
  linear_combination 2*x*h - (p+q*t+x/2)*z - t*G*(3*x-2*t)*p0

lemma solveShift {x t G Z p q : K} (tn : t ≠ 0)
    (tx : t ≠ x) (ng : G ≠ 0)
    (z : 2*x*Z = t*G*(3*x-2*t))
    (h : t^3*G/4+(p+q*t)*Z = x^2*(t*G/2-Z)) (p0 : p+q*x = -x^2/2) :
    2*den x t*q = -x*(t-x) := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr tx) tn) ng)
  unfold den
  linear_combination 4*x*h - 2*(p+q*t+x^2)*z - 2*t*G*(3*x-2*t)*p0

lemma Pair.slopes (L : Pair S X T) :
    let x := c A X
    let t := c A T
    den x t ≠ 0 ∧ (∀ i, den x t * A S.err i = x*(c A i-x)*S.err i) ∧
    (∀ i, den x t*(A (c A^2*S.g) i-c A i^3*S.g i/4) =
      -(den x t*x^2+x*(t-x)*(c A i-x))*S.err i/2) := by
  obtain ⟨p,q,h⟩ := S.eq4
  obtain ⟨a,l,k⟩ := S.eq3
  have z := L.reg (le_refl T)
  unfold Regular at z
  have e := h X
  rw [S.ex X S.err (by
    intro j hj
    simp [err,L.pre j hj,S.ex j S.g (fun u hu => L.pre u (hu.trans hj))]),S.errFirst L.pre] at e
  have p0 := (mul_eq_zero.mp e.symm).resolve_right
    (div_ne_zero (mul_ne_zero L.xn L.xg) (by norm_num))
  have l0 := k X
  rw [S.ex X _ (by intro j hj;simp [L.pre j hj]),S.errFirst L.pre] at l0
  have a0 : a+l*c A X = -(c A X)^2/2 := by
    apply mul_left_cancel₀ (mul_ne_zero L.xn L.xg)
    linear_combination -2*l0
  obtain ⟨e1,e2⟩ := L.tValues
  rw [k,S.eq1] at e1
  rw [h,S.eq1] at e2
  have pq := solveSlope L.tn L.tx L.tg z e2 p0
  have al := solveShift L.tn L.tx L.tg z e1 a0
  dsimp only
  refine ⟨left_ne_zero_of_mul (pq.symm ▸ L.xn),?_,?_⟩
  · intro i
    rw [h]
    linear_combination S.err i * ((c A i-c A X)*pq + den (c A X) (c A T)*p0)
  · intro i
    rw [k]
    linear_combination S.err i/2 * ((c A i-c A X)*al + 2*den (c A X) (c A T)*a0)
end Single

namespace Single
variable {S : Single A b} {X T U : Fin n}

structure Third (S : Single A b) (X T U : Fin n) : Prop extends Pair S X T where
  ug : S.g U ≠ 0
  ux : c A U ≠ c A X
  ut : c A U ≠ c A T
  early3 : ∀ j, j < U → S.g j ≠ 0 → c A j = c A X ∨ c A j = c A T

lemma getThird (L : Pair S X T) : ∃ U, Third S X T U := by
  obtain ⟨U,⟨a,d,e⟩,hp⟩ := first (S.extra (c A X) (c A T))
  refine ⟨U,L,a,d,e,?_⟩
  intro j hj ne
  by_contra! hn
  exact hp j hj ⟨ne,hn⟩

def branch (x t u g z : K) :=
  (x+t)*(u^2*g/3-2*x/3*z) - x*t*(u*g/2-z)

def remR (x t u g z : K) :=
  den x t * (branch x t u g z - u^3*g/4) +
  (den x t*x^2+x*(t-x)*(u-x))*z/2

def remV (x t u g z : K) :=
  den x t*(3*x/2*(u^2*g/3-2*x/3*z)-branch x t u g z)-x^2*(u-x)*z

lemma Third.expandA (H : Third S X T U) (le : i ≤ U) :
    A (c A^2*S.g) i = branch (c A X) (c A T) (c A i) (S.g i) (S.err i) := by
  have eq : A (c A^2*S.g) i = A ((c A X+c A T) • (c A*S.g) -
      (c A X*c A T) • S.g) i := by
    apply S.ex.eq_at
    intro j hj
    by_cases e : S.g j = 0
    · simp [e]
    rcases H.early3 j (hj.trans_le le) e with h|h <;> simp [h] <;> ring
  rw [eq,map_sub,map_smul,map_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,H.toPair.eq2',S.eq1]
  rfl

lemma Third.relationR (H : Third S X T U) (le : i ≤ U) :
    remR (c A X) (c A T) (c A i) (S.g i) (S.err i) = 0 := by
  unfold remR
  rw [← H.expandA le,H.toPair.slopes.2.2]
  ring

lemma Third.relationV (H : Third S X T U) (le : i ≤ U)
    (hp : ∀ j, j < i → S.Regular (c A X) j) :
    remV (c A X) (c A T) (c A i) (S.g i) (S.err i) = 0 := by
  have e : A (c A X • S.err) i =
      A ((3*c A X/2) • (c A*S.g)-c A^2*S.g) i := by
    apply S.ex.eq_at
    intro j hj
    have hj' := hp j hj
    unfold Regular at hj'
    simp only [Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul]
    linear_combination hj'/2
  rw [map_smul,map_sub,map_smul,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,H.toPair.eq2',H.expandA le] at e
  unfold remV
  rw [← e, mul_left_comm, H.toPair.slopes.2.1]
  ring

lemma forcesRegular {x t u g z : K} (nd : den x t ≠ 0) (nt : u ≠ t)
    (hr : remR x t u g z = 0) (hv : remV x t u g z = 0) :
    2*x*z = u*g*(3*x-2*u) := by
  apply mul_left_cancel₀ (mul_ne_zero nd (sub_ne_zero.mpr (Ne.symm nt)))
  unfold remR remV branch den at *
  linear_combination 8*hr + 2*hv

lemma Third.abnormal (H : Third S X T U) : ¬ S.Regular (c A X) U := by
  intro h
  have r := H.relationR (le_refl U)
  have nz := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero H.ug
    (S.nzNode U H.ug)) H.toPair.xn) (sub_ne_zero.mpr H.ut.symm)) (sub_ne_zero.mpr H.ux.symm)
  apply nz
  unfold remR branch den at r
  unfold Regular at h
  linear_combination -4*r + (-4*(c A T)^2+3*c A T*c A U+5*c A T*c A X-3*c A U*c A X)/3*h

lemma Third.exceptional (H : Third S X T U) :
    ∃ j, j < U ∧ c A j = c A T ∧ ¬ S.Regular (c A X) j ∧ c A T = 2*c A X := by
  obtain ⟨j,⟨le,hn⟩,p⟩ := first (p:=fun i => i ≤ U ∧ ¬ S.Regular (c A X) i)
    ⟨U,le_refl U,H.abnormal⟩
  have prev : ∀ i, i < j → S.Regular (c A X) i := by
    intro i hi
    by_contra h
    exact p i hi ⟨hi.le.trans le,h⟩
  have r := H.relationR le
  have eq : c A j = c A T := by
    by_contra h
    exact hn (forcesRegular H.toPair.slopes.1 h r (H.relationV le prev))
  have lt : j < U := le.lt_of_ne (by rintro rfl; exact H.ut eq)
  refine ⟨j,lt,eq,hn,?_⟩
  unfold Regular at hn
  rw [eq] at hn r
  by_contra ne
  apply mul_ne_zero (mul_ne_zero H.toPair.tn (sub_ne_zero.mpr (Ne.symm ne))) (sub_ne_zero.mpr hn)
  unfold remR branch den at r
  linear_combination 12*r

lemma Third.radau (H : Third S X T U) :
    P (c A T) = 0 ∧ c A T = 2*c A X ∧
    c A U * (c A U - c A T)^2 * P (c A X) = (c A X)^3*P (c A U) := by
  obtain ⟨j,_,je,jn,tx⟩ := H.exceptional
  obtain ⟨p,q,h⟩ := S.eq5
  have rt := H.toPair.reg (le_refl T)
  have rx := S.errFirst H.pre
  have et := h T
  have ej := h j
  have ex := h X
  have eu := h U
  unfold Regular at rt jn
  rw [je] at ej jn
  have tt : 2*c A X*P (c A T) = (p+q*c A T)*(c A T*(3*c A X-2*c A T)) := by
    apply mul_right_cancel₀ H.tg
    linear_combination 2*c A X*et + (p+q*c A T)*rt
  have pq : p+q*c A T = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr jn)
    linear_combination S.g j*tt - 2*c A X*ej
  have pr : P (c A T) = 0 := by
    rw [pq,zero_mul] at et
    exact (mul_eq_zero.mp et).resolve_right H.tg
  refine ⟨pr,tx,?_⟩
  have pe : (c A X)^2*q = -2*P (c A X) := by
    rw [tx] at pq
    rw [rx] at ex
    apply mul_right_cancel₀ H.xg
    linear_combination 2*ex + c A X*S.g X*pq
  have r := H.relationR (le_refl U)
  rw [tx] at r
  have un := H.ut
  rw [tx] at un
  have ez : 2*c A X*S.err U = -(c A U*S.g U*(c A U-c A T)) := by
    rw [tx]
    apply mul_left_cancel₀ (mul_ne_zero H.toPair.xn (sub_ne_zero.mpr un.symm))
    unfold remR branch den at r
    linear_combination -4*r
  apply mul_right_cancel₀ H.ug
  linear_combination -(c A X)^3 * eu - (c A X)^3*S.err U*pq -
    c A X * (c A U-c A T)*S.err U*pe + (c A U-c A T)*P (c A X)*ez
end Single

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
    b (c A^m * S.quart x t w) = RK79.Single.M x t w m := by
  have hs (r : ℕ) : c A^m*(c A^r*S.g) = c A^(m+r)*S.g := by rw [pow_add,mul_assoc]
  have hs' : c A^m*(c A*S.g) = c A^(m+1)*S.g := by rw [pow_succ,mul_assoc]
  simp only [quart,mul_sub,mul_add,mul_smul_comm,hs,hs',map_sub,map_add,map_smul,smul_eq_mul,
    S.mom (m+3) (by omega),S.mom (m+2) (by omega),S.mom (m+1) (by omega),S.mom m (by omega)]
  unfold RK79.Single.M
  push_cast
  ring

lemma Third.nodes (H : Third S X T U) :
    P (c A T) = 0 ∧ c A X = c A T / 2 ∧ c A U = RK79.Single.lastRoot (c A T) := by
  obtain ⟨p,tx,h⟩ := H.radau
  have xt : c A X = c A T / 2 := by linear_combination -tx/2
  have n := H.ux
  rw [xt] at h n
  exact ⟨p,xt,RK79.Single.uniqueLast p n H.ut h⟩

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
    finrank K (S.vanish X T j U) + 6 ≤ finrank K (E A 5) := by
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
  omega
end Single
end RK79.Direct
