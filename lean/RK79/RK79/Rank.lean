module

public import RK79.Six

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

namespace Single
variable {S : Single A b} {X T U : Fin n}

lemma twoTests {D : Space K n} (bd : finrank K D ≤ 2) (b f : Wt K n)
    (hu : u ∈ D) (hv : v ∈ D) (nu : b u ≠ 0) (ne : b u*f v - b v*f u ≠ 0)
    {w : RK79.V K n} (hw : w ∈ D) (bw : b w = 0) (fw : f w = 0) : w = 0 := by
  have d1 := cutDrop b hu nu
  have z : b u • v - b v • u ∈ cut D b :=
    ⟨sub_mem (smul_mem _ _ hv) (smul_mem _ _ hu),by simp [LinearMap.mem_ker,mul_comm]⟩
  have d2 := cutDrop f z (by simpa only [map_sub,map_smul,smul_eq_mul] using ne)
  have h : cut (cut D b) f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have mw : w ∈ cut (cut D b) f := ⟨⟨hw,bw⟩,fw⟩
  rw [h] at mw
  exact mw

theorem impossible (S : Single A b) : False := by
  obtain ⟨X,T,L⟩ := getPair S
  obtain ⟨U,H⟩ := getThird L
  obtain ⟨j,lj,jt,ab,_⟩ := H.exceptional
  obtain ⟨hp,xt,ut⟩ := H.nodes
  let t := c A T
  let w := c A U
  let G := S.quart (c A X) t w
  let D := S.vanish X T j U
  have leO : S.o ≤ U := le_of_not_gt fun h => H.ug (S.gpre U h)
  have leX : X ≤ U := le_of_not_gt fun h => H.ug (L.pre U h)
  have leT : T ≤ U := le_of_not_gt fun h => H.ux (L.early U h H.ug)
  have pack (v : RK79.V K n) (mem : v ∈ E A 5) (zero : ∀ i, i ≤ U → v i = 0) :
      v ∈ D :=
    ⟨⟨⟨⟨⟨⟨mem,zero 0 (Fin.zero_le _)⟩,zero _ leO⟩,zero _ leX⟩,zero _ leT⟩,zero _ lj.le⟩,zero _ le_rfl⟩
  have g0 (i : Fin n) (le : i ≤ U) : G i = 0 := by
    unfold G
    rw [quartVal]
    rcases le.eq_or_lt with rfl | lt
    · simp [w]
    by_cases gi : S.g i = 0
    · rw [gi,mul_zero]
    rcases H.early3 i lt gi with e|e
    · simp [e]
    · simp [e,t]
  have eg : G ∈ E A 4 := S.quartMem _ _ _
  have dG := pack G (emono _ (by decide : 4 ≤ 5) eg) g0
  have dC := pack (c A*G) (Eprod eg) (by intro i hi;simp [g0 i hi])
  have dA := pack (A G) (Estep eg) (fun i hi => S.ex i G (fun k hk => g0 k (hk.le.trans hi)))
  have mg (r : ℕ) (hr : r ≤ 2) : b (c A^r*G) = moment t r := by
    unfold G
    rw [S.quartMoment _ _ _ r hr,xt,show w = lastRoot t from ut]
    rfl
  have bm : b G = moment t 0 := by simpa using mg 0 (by decide)
  have cm : b (c A*G) = moment t 1 := by simpa using mg 1 (by decide)
  have fm : b (c A*(c A*G)) = moment t 2 := by
    rw [← mul_assoc,← sq]; simpa using mg 2 (by decide)
  let f := diff A b 0
  have fe (v : RK79.V K n) : f v = b (c A*v) := by simp [f,diff_val]
  have ne : b G * f (c A*G) - b (c A*G)*f G ≠ 0 := by
    rw [fe,fe,fm,cm,bm]
    exact minor_ne hp
  have ng : b G ≠ 0 := by rw [bm];exact moment_ne hp
  have eq : A G - coefficient t • (c A*G-w • G) = 0 := by
    apply twoTests (H.six jt ab) b f dG dC ng ne
      (D.sub_mem dA (D.smul_mem _ (D.sub_mem dC (D.smul_mem _ dG))))
    · rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,
        S.ord.d0 (emono _ (by decide : 4 ≤ 5) eg),bm,cm,show w = lastRoot t from ut,
        solve0 hp,sub_self]
    · rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,fe,fe,fe,
        S.ord.d1 eg,bm,cm,fm,show w = lastRoot t from ut]
      have e : b (c A^2*G) = moment t 2 := by rw [← mul_assoc,← sq] at fm; exact fm
      rw [e,solve1 hp,sub_self]
  obtain ⟨i,hi,nn⟩ := leading (show G ≠ 0 by intro e;rw [e,map_zero] at ng;contradiction)
  have nw : c A i ≠ w := by
    intro e
    apply nn
    unfold G
    rw [quartVal,e];ring
  have z := congrFun eq i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.zero_apply,S.ex i G hi,
    ← sub_mul] at z
  exact mul_ne_zero (coefficient_ne hp) (mul_ne_zero (sub_ne_zero.mpr nw) nn)
    (by linear_combination -z)
end Single

/-- The order-seven rank barrier, allowing coincident abscissae and zero weights. -/
theorem rank_ge_nine {m : ℕ} {A : Op K m} {b : Wt K m} (ha : Explicit A)
    (hb : Seven A b) : 9 ≤ finrank K (E A 5) := by
  have : NeZero m := ⟨by
    intro e
    have h : (1 : V K m) = 0 := by subst m; exact funext fun i => Fin.elim0 i
    have h1 := hb.one;rw [h,map_zero] at h1;exact zero_ne_one h1⟩
  by_contra! bd
  have h : Low A b := ⟨ha,hb,by omega⟩
  by_cases mm : Multi A
  · exact multiImpossible h mm
  · obtain ⟨S⟩ := toSingle h mm
    exact S.impossible

theorem stages_ge_nine {m : ℕ} {A : Op K m} {b : Wt K m}
    (ha : Explicit A) (hb : Seven A b) : 9 ≤ m := by
  simpa [V,finrank_pi] using (rank_ge_nine ha hb).trans (E A 5).finrank_le

theorem full_nine {A : Op K 9} {b : Wt K 9} (ha : Explicit A) (hb : Seven A b) :
    E A 5 = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_le le_top
  simpa [V,finrank_pi] using rank_ge_nine ha hb

theorem D_one {A : Op K 9} {b : Wt K 9} (ha : Explicit A) (hb : Seven A b)
    (v : V K 9) : b (A v) = b ((1-c A)*v) := by
  rw [sub_mul,one_mul,map_sub]
  exact hb.d0 (by rw [full_nine ha hb];trivial)
end RK79
