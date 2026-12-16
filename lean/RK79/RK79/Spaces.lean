module

public import RK79.Flag

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}

variable [NeZero n]

lemma c0 (ha : Explicit A) : c A 0 = 0 := ha 0 1 (by intro j hj; exact False.elim (Nat.not_lt_zero _ (show j.val < 0 from hj)))

def W (A : Op K n) (b : Wt K n) : Space K n where
  carrier := {v | v ∈ E A 4 ∧ v 0 = 0 ∧ b v = 0 ∧ b (c A*v) = 0 ∧ b (c A^2*v) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨a,h,i,j,k⟩ ⟨a',h',i',j',k'⟩
    exact ⟨add_mem a a',by simp [h,h'],by simp [i,i'],by simp [mul_add,j,j'],by simp [mul_add,k,k']⟩
  smul_mem' := by
    rintro r v ⟨a,h,i,j,k⟩
    exact ⟨smul_mem _ r a,by simp [h],by simp [i],by simp [j],by simp [k]⟩

def R (A : Op K n) (b : Wt K n) : Space K n where
  carrier := {v | v ∈ W A b ∧ c A*v ∈ W A b ∧ A v ∈ W A b}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨a,h,i⟩ ⟨a',h',i'⟩
    exact ⟨add_mem a a',by rw [mul_add];exact add_mem h h',by rw [map_add];exact add_mem i i'⟩
  smul_mem' := by
    rintro r v ⟨a,h,i⟩
    exact ⟨smul_mem _ r a,by rw [mul_smul_comm];exact smul_mem _ r h,by rw [map_smul];exact smul_mem _ r i⟩

lemma wdata (h : v ∈ W A b) :
    v ∈ E A 4 ∧ v 0 = 0 ∧ b v = 0 ∧ b (c A*v) = 0 ∧ b (c A^2*v) = 0 := h

lemma rdata (h : v ∈ R A b) : v ∈ W A b ∧ c A*v ∈ W A b ∧ A v ∈ W A b := h
lemma rwle : R A b ≤ W A b := fun _ h => (rdata h).1
lemma wele : W A b ≤ E A 4 := fun _ h => (wdata h).1

lemma Hom.inW {k : ℕ} (h : Hom A k v 0) (hb : Seven A b) (e : v 0 = 0)
    (le : k ≤ 4 := by decide) : v ∈ W A b := by
  refine ⟨h.mem le,e,?_,?_,?_⟩
  · rw [h.eval hb (by omega),zero_div]
  · rw [((hc A).prod h).eval hb (by omega),mul_zero,zero_div]
  · rw [((hpow A 2).prod h).eval hb (by omega),mul_zero,zero_div]

lemma Hom.inR {k : ℕ} (h : Hom A k v 0) (ha : Explicit A) (hb : Seven A b) (e : v 0 = 0)
    (le : k ≤ 3 := by decide) : v ∈ R A b := by
  have hc' : Hom A (1+k) (c A*v) 0 := by simpa using (hc A).prod h
  have hs : Hom A (k+1) (A v) 0 := by simpa using h.step
  exact ⟨h.inW hb e (by omega),hc'.inW hb (by simp [e]) (by omega),
    hs.inW hb (ha 0 v (by intro j hj; exact False.elim (Nat.not_lt_zero _ (show j.val < 0 from hj)))) (by omega)⟩

lemma y0 (ha : Explicit A) : y A 0 = 0 := by
  simp [y,c0 ha,ha 0 (c A) (by intro j hj; exact False.elim (Nat.not_lt_zero _ (show j.val < 0 from hj)))]
lemma yr (ha : Explicit A) (hb : Seven A b) : y A ∈ R A b := (hy A).inR ha hb (y0 ha)
lemma cyr (ha : Explicit A) (hb : Seven A b) : c A*y A ∈ R A b := by
  have h : Hom A 3 (c A*y A) 0 := by simpa using (hc A).prod (hy A)
  exact h.inR ha hb (by simp [c0 ha])
lemma ayr (ha : Explicit A) (hb : Seven A b) : A (y A) ∈ R A b := by
  have h : Hom A 3 (A (y A)) 0 := by simpa using (hy A).step
  exact h.inR ha hb (ha 0 _ (by intro j hj; exact False.elim (Nat.not_lt_zero _ (show j.val < 0 from hj))))
lemma zr (ha : Explicit A) (hb : Seven A b) : z A ∈ R A b :=
  (hz A).inR ha hb (by simp [z,c0 ha,ha 0 (c A^2) (by intro j hj; exact False.elim (Nat.not_lt_zero _ (show j.val < 0 from hj)))])
lemma qw (ha : Explicit A) (hb : Seven A b) : q A ∈ W A b :=
  (hq A).inW hb (by simp [q,c0 ha,ha 0 (c A^3) (by intro j hj; exact False.elim (Nat.not_lt_zero _ (show j.val < 0 from hj)))])
lemma yyw (ha : Explicit A) (hb : Seven A b) : y A*y A ∈ W A b := by
  have h : Hom A 4 (y A*y A) 0 := by simpa using (hy A).prod (hy A)
  exact h.inW hb (by simp [y0 ha])

lemma radVal (A : Op K n) (i : Fin n) : rad A i = c A i * P (c A i) := by
  simp [rad,P]; ring

lemma radw (ha : Explicit A) (hb : Seven A b) : rad A ∈ W A b := by
  have m (j : ℕ) (h : j ≤ 4) := (hpow A j).mem (l := 4) h
  have m2 := hb.mom 2
  have m3 := hb.mom 3
  have m4 := hb.mom 4
  have m5 := hb.mom 5
  have m6 := hb.mom 6
  refine ⟨?_,by simp [radVal,c0 ha],?_,?_,?_⟩
  · exact sub_mem (add_mem (sub_mem (smul_mem _ _ ((hc A).mem (by decide)))
      (smul_mem _ _ (m 2 (by decide)))) (smul_mem _ _ (m 3 (by decide))))
      (smul_mem _ _ (m 4 (by decide)))
  · norm_num [rad,hb.c1,m2,m3,m4]
  · have hh (i : ℕ) : c A * c A ^ i = c A ^ (i+1) := (pow_succ' _ i).symm
    norm_num [rad,mul_sub,mul_add,mul_smul_comm,hh,← sq,m2,m3,m4,m5]
  · have hh (i : ℕ) : c A ^ 2 * c A ^ i = c A ^ (2+i) := (pow_add _ _ _).symm
    norm_num [rad,mul_sub,mul_add,mul_smul_comm,hh,← pow_succ,m3,m4,m5,m6]

lemma ynz (ha : Explicit A) (hb : Seven A b) : y A ≠ 0 := by
  have cn : c A ≠ 0 := by intro h; have := hb.c1; rw [h,map_zero] at this; norm_num at this
  obtain ⟨i,hp,hn⟩ := leading cn
  intro h
  have := congrFun h i
  simp [y,ha i _ hp,hn] at this

/-- Detecting a cubic by one evaluation and three moments. -/
lemma poly3 (ha : Explicit A) (hb : Seven A b) (a d f g : K)
    (h : a • (1 : V K n) + d • c A + f • c A^2 + g • c A^3 ∈ W A b) :
    a = 0 ∧ d = 0 ∧ f = 0 ∧ g = 0 := by
  obtain ⟨_,e,x,y',z'⟩ := wdata h
  simp [c0 ha] at e
  subst a
  have m2 := hb.mom 2
  have m3 := hb.mom 3
  have m4 := hb.mom 4
  have m5 := hb.mom 5
  have hh (i : ℕ) : c A * c A ^ i = c A ^ (i+1) := (pow_succ' _ i).symm
  have gg (i : ℕ) : c A ^ 2 * c A ^ i = c A ^ (2+i) := (pow_add _ _ _).symm
  have tt : c A ^ 2 * c A = c A^3 := by ring
  norm_num [mul_add,mul_smul_comm,gg,hh,tt,← sq,hb.c1,m2,m3,m4,m5] at x y' z'
  refine ⟨rfl,?_,?_,?_⟩
  · linear_combination 72*x - 240*y' + 180*z'
  · linear_combination -240*x + 900*y' - 720*z'
  · linear_combination 180*x - 720*y' + 600*z'

lemma wdim (ha : Explicit A) (hb : Seven A b) (bd : finrank K (E A 5) ≤ 8) :
    finrank K (W A b) ≤ 3 := by
  let S := W A b
  let T := extS S 1
  let U := extS T (c A)
  let F := extS U (c A^2)
  have no1 : (1 : V K n) ∉ S := by intro h; have := (wdata h).2.1; simp at this
  have no2 : c A ∉ T := by
    intro h
    obtain ⟨a,e⟩ := ext_iff.mp h
    have := (poly3 ha hb (-a) 1 0 0 (by simpa [sub_eq_add_neg,add_comm] using e)).2.1
    exact one_ne_zero this
  have no3 : c A^2 ∉ U := by
    intro h
    obtain ⟨d,e⟩ := ext_iff.mp h
    obtain ⟨a,e⟩ := ext_iff.mp e
    exact one_ne_zero (poly3 ha hb (-a) (-d) 1 0 (by simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using e)).2.2.1
  have no4 : c A^3 ∉ F := by
    intro h
    obtain ⟨f,e⟩ := ext_iff.mp h
    obtain ⟨d,e⟩ := ext_iff.mp e
    obtain ⟨a,e⟩ := ext_iff.mp e
    exact one_ne_zero (poly3 ha hb (-a) (-d) (-f) 1 (by simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using e)).2.2.2
  have le : F ≤ E A 4 := ext_le (ext_le (ext_le wele ((hone A).mem (by decide)))
    ((hc A).mem (by decide))) ((hpow A 2).mem (by decide))
  have low := dimUp le ((hpow A 3).mem (by decide)) no4
  have upper : finrank K (E A 4) < finrank K (E A 5) :=
    lt_of_not_ge fun h => strict ha hb (Submodule.eq_of_le_of_finrank_le (emono _ (by decide)) h)
  rw [show F = extS U (c A^2) from rfl,ext_rank no3,show U = extS T (c A) from rfl,
      ext_rank no2,show T = extS S 1 from rfl,ext_rank no1] at low
  change finrank K S ≤ 3
  omega
end RK79
