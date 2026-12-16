module

public import RKRank.Multi7
public import RKRank.Node7

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79.Direct
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

namespace Single
variable {S : Single A b} {X T U : Fin n}

theorem singleRank (S : Single A b) : 9 ≤ finrank K (E A 5) := by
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
  have mg (r : ℕ) (hr : r ≤ 2) : b (c A^r*G) = RK79.Single.moment t r := by
    unfold G
    rw [S.quartMoment _ _ _ r hr,xt,show w = RK79.Single.lastRoot t from ut]
    rfl
  have bm : b G = RK79.Single.moment t 0 := by simpa using mg 0 (by decide)
  have cm : b (c A*G) = RK79.Single.moment t 1 := by simpa using mg 1 (by decide)
  have fm : b (c A*(c A*G)) = RK79.Single.moment t 2 := by
    rw [← mul_assoc,← sq]; simpa using mg 2 (by decide)
  let f := diff A b 0
  have fe (v : RK79.V K n) : f v = b (c A*v) := by simp [f,diff_val]
  have ne : b G * f (c A*G) - b (c A*G)*f G ≠ 0 := by
    rw [fe,fe,fm,cm,bm]
    exact RK79.Single.minor_ne hp
  have ng : b G ≠ 0 := by rw [bm];exact RK79.Single.moment_ne hp


  let V := A G - RK79.Single.coefficient t • (c A*G-w • G)
  have mv : V ∈ D := D.sub_mem dA (D.smul_mem _ (D.sub_mem dC (D.smul_mem _ dG)))
  have tests : b V = 0 ∧ f V = 0 := by
    unfold V
    constructor
    · rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,
        S.ord.d0 (emono _ (by decide : 4 ≤ 5) eg),bm,cm,show w = RK79.Single.lastRoot t from ut,
        RK79.Single.solve0 hp,sub_self]
    · rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,fe,fe,fe,
        S.ord.d1 eg,bm,cm,fm,show w = RK79.Single.lastRoot t from ut]
      have e : b (c A^2*G) = RK79.Single.moment t 2 := by rw [← mul_assoc,← sq] at fm; exact fm
      rw [e,RK79.Single.solve1 hp,sub_self]


  have nz : V ≠ 0 := by
    intro eq
    unfold V at eq
    obtain ⟨i,hi,nn⟩ := leading (show G ≠ 0 by intro e;rw [e,map_zero] at ng;contradiction)
    have nw : c A i ≠ w := by
      intro e
      apply nn
      unfold G
      rw [quartVal,e];ring
    have z := congrFun eq i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.zero_apply,S.ex i G hi,
      ← sub_mul] at z
    exact mul_ne_zero (RK79.Single.coefficient_ne hp) (mul_ne_zero (sub_ne_zero.mpr nw) nn)
      (by linear_combination -z)
  have d1 := cutDrop b dG ng
  have aux : b G • (c A*G) - b (c A*G) • G ∈ cut D b :=
    ⟨sub_mem (smul_mem _ _ dC) (smul_mem _ _ dG),by simp [LinearMap.mem_ker,mul_comm]⟩
  have d2 := cutDrop f aux (by simpa only [map_sub,map_smul,smul_eq_mul] using ne)
  have d3 := dimUp (bot_le : (⊥ : Space K n) ≤ cut (cut D b) f)
    (show V ∈ cut (cut D b) f from ⟨⟨mv,tests.1⟩,tests.2⟩) (by simpa using nz)
  have d6 : finrank K D + 6 ≤ finrank K (E A 5) := H.six jt ab
  omega
end Single

/-- Direct order-seven bound. Neither branch assumes an upper bound on E₅. -/
theorem rank_ge_nine {m : ℕ} {A : Op K m} {b : Wt K m} (ha : Explicit A)
    (hb : Seven A b) : 9 ≤ finrank K (E A 5) := by
  have : NeZero m := ⟨by
    intro e
    have h : (1 : V K m) = 0 := by subst m; exact funext fun i => Fin.elim0 i
    have h1 := hb.one;rw [h,map_zero] at h1;exact zero_ne_one h1⟩


  by_cases small : finrank K (W A b) ≤ 3
  · have h : Small A b := ⟨ha,hb,small⟩
    by_cases mm : Multi A
    · exact multiRank h mm
    obtain ⟨S⟩ := toSingle h mm
    exact S.singleRank
  have sp := splitRank ha hb
  have gr : finrank K (E A 4) < finrank K (E A 5) :=
    lt_of_not_ge fun h => strict ha hb (Submodule.eq_of_le_of_finrank_le (emono _ (by decide)) h)
  omega
end RK79.Direct
