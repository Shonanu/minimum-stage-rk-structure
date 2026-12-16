module

public import RK79.Nodes

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

def cut (S : Space K n) (L : Wt K n) := S ⊓ LinearMap.ker L
lemma cutDrop {S : Space K n} (L : Wt K n) (hu : u ∈ S) (hne : L u ≠ 0) :
    finrank K (cut S L) + 1 ≤ finrank K S :=
  dimUp inf_le_left hu (fun h => hne h.2)
def pt (i : Fin n) : Wt K n := LinearMap.proj i
lemma pt_apply (i : Fin n) (v : V K n) : pt i v = v i := rfl
def diff (A : Op K n) (b : Wt K n) (f : K) : Wt K n where
  toFun v := b (c A*v)-f*b v
  map_add' := by intros; simp [mul_add];ring
  map_smul' := by intros; simp;ring
lemma diff_val (f : K) (v : V K n) : diff A b f v = b (c A*v)-f*b v := rfl

def nxt (A : Op K n) (x : K) (v : V K n) := c A*v-x • v
lemma nxtVal (A : Op K n) (x : K) (v : V K n) (i : Fin n) :
    nxt A x v i = (c A i - x)*v i := by simp [nxt,sub_mul]

lemma nxtMem {m : ℕ} (x : K) (hv : v ∈ E A m) : nxt A x v ∈ E A (m+1) :=
  sub_mem (Eprod hv) (smul_mem _ _ (emono A (Nat.le_succ m) hv))

variable {x v' w t : Fin n}
lemma Four.cost (H : Four A x v' w t) (S : Space K n)
    (h0 : y A ∈ S) (h1 : nxt A (c A x) (y A) ∈ S)
    (h2 : nxt A (c A v') (nxt A (c A x) (y A)) ∈ S)
    (h3 : nxt A (c A w) (nxt A (c A v') (nxt A (c A x) (y A))) ∈ S) :
    4 ≤ finrank K S := by
  let S1 := cut S (pt x)
  let S2 := cut S1 (pt v')
  let S3 := cut S2 (pt w)
  have a : finrank K S1 + 1 ≤ finrank K S := cutDrop _ h0 H.nx
  have b1 : finrank K S2 + 1 ≤ finrank K S1 :=
    cutDrop _ (show nxt A (c A x) (y A) ∈ S1 from ⟨h1,by
      change nxt A _ _ x = 0; simp [nxtVal]⟩) (by simp [pt_apply,nxtVal,sub_ne_zero.mpr H.vx,H.nv])
  have b2 : finrank K S3 + 1 ≤ finrank K S2 := by
    apply cutDrop (pt w) (u := nxt A (c A v') (nxt A (c A x) (y A)))
    · exact ⟨⟨h2,by simp [LinearMap.mem_ker,pt_apply,nxtVal]⟩,by simp [LinearMap.mem_ker,pt_apply,nxtVal]⟩
    · simp [pt_apply,nxtVal,sub_ne_zero.mpr H.wx,sub_ne_zero.mpr H.wv,H.nw]
  have b3 := cutDrop (S:=S3) (pt t) (u:=nxt A (c A w) (nxt A (c A v') (nxt A (c A x) (y A))))
    (by exact ⟨⟨⟨h3,by simp [LinearMap.mem_ker,pt_apply,nxtVal]⟩,by simp [LinearMap.mem_ker,pt_apply,nxtVal]⟩,
      by simp [LinearMap.mem_ker,pt_apply,nxtVal]⟩)
    (by simp [pt_apply,nxtVal,sub_ne_zero.mpr H.tx,sub_ne_zero.mpr H.tv,sub_ne_zero.mpr H.tw,H.nt])
  omega

lemma delayed (h : Low A b) (m : Multi A) (D : Two A i j) (H : Four A x v' w t)
    (hv : v ∈ E A 5) (e0 : v 0 = 0) (ei : v i = 0) (ej : v j = 0) :
    diff A b (other (c A i) (c A j)) v = 0 := by
  by_contra nn
  let d := c A i
  let e := c A j
  let f := other d e
  let S1 := cut (E A 5) (pt 0)
  let S2 := cut S1 (pt i)
  let S3 := cut S2 (pt j)
  let S4 := cut S3 (diff A b f)
  let S5 := cut S4 b
  have d0 : d ≠ 0 := D.d.2
  have e0' : e ≠ 0 := D.e.2
  have ed : e ≠ d := D.ne
  have a1 : finrank K S1+1 ≤ finrank K (E A 5) :=
    cutDrop _ ((hone A).mem (by decide)) one_ne_zero
  have a2 : finrank K S2+1 ≤ finrank K S1 :=
    cutDrop _ (show c A ∈ S1 from ⟨(hc A).mem (by decide),c0 h.ex⟩) d0
  have a3 : finrank K S3+1 ≤ finrank K S2 := by
    have ff : nxt A d (c A) ∈ S2 :=
      ⟨⟨emono _ (by decide : 2 ≤ 5) (nxtMem _ ((hc A).mem le_rfl)),
        show nxt A d (c A) 0 = 0 by simp [nxtVal,c0 h.ex]⟩,
        show nxt A d (c A) i = 0 by simp [nxtVal,d]⟩
    apply cutDrop (pt j) ff
    rw [pt_apply,nxtVal]
    exact mul_ne_zero (sub_ne_zero.mpr ed) e0'
  have a4 : finrank K S4+1 ≤ finrank K S3 := cutDrop _ (show v ∈ S3 from ⟨⟨⟨hv,e0⟩,ei⟩,ej⟩) nn
  let L := c A^3-(d+e) • c A^2+(d*e) • c A
  have hL (k : Fin n) : L k = c A k*(c A k-d)*(c A k-e) := by simp [L];ring
  have bL : b L = 1/4-(d+e)/3+d*e/2 := by
    simp only [L,map_add,map_sub,map_smul,smul_eq_mul,h.ord.c1,h.ord.mom 2,h.ord.mom 3]
    push_cast;ring
  have cL : b (c A*L) = 1/5-(d+e)/4+d*e/3 := by
    rw [show c A*L = c A^4-(d+e) • c A^3+(d*e) • c A^2 by ext k; simp [hL];ring]
    simp only [map_add,map_sub,map_smul,smul_eq_mul,h.ord.mom 2,h.ord.mom 3,h.ord.mom 4]
    push_cast;ring
  have hp : P d = 0 := h.root m D.d.1 d0
  have hq := Qeq hp (h.root m D.e.1 e0') ed
  have dl : diff A b f L = 0 := by
    rw [diff_val,cL,bL]
    unfold f other
    unfold P at hp
    unfold Q at hq
    linear_combination hp/70 + (1/105-d/70)*hq
  have ml : L ∈ E A 5 := add_mem (sub_mem ((hpow A 3).mem (by decide))
    (smul_mem _ _ ((hpow A 2).mem (by decide)))) (smul_mem _ _ ((hc A).mem (by decide)))
  have a5 : finrank K S5+1 ≤ finrank K S4 := cutDrop b (show L ∈ S4 from
    ⟨⟨⟨⟨ml,show L 0 = 0 by simp [hL,c0 h.ex]⟩,show L i = 0 by simp [hL,d]⟩,
    show L j = 0 by simp [hL,e]⟩,dl⟩) (bL ▸ lagNz hp hq)
  have ok (u : V K n) (mem : u ∈ E A 5) (zero : ∀ l, y A l = 0 → u l = 0)
      (bu : b u = 0) (cu : b (c A*u) = 0) : u ∈ S5 :=
    ⟨⟨⟨⟨⟨mem,zero 0 (y0 h.ex)⟩,zero i D.d.1⟩,zero j D.e.1⟩,show diff A b f u = 0 by
      rw [diff_val,cu,bu,mul_zero,sub_zero]⟩,bu⟩
  have mz (k : ℕ) (hk : k ≤ 4) : b (c A^k * y A) = 0 := by
    rw [((hpow A k).prod (hy A)).eval h.ord (by omega),mul_zero,zero_div]
  have z0 : b (y A) = 0 := by simpa using mz 0 (by decide)
  have z1 : b (c A*y A) = 0 := by simpa using mz 1 (by decide)
  have z2 := mz 2 (by decide)
  have z3 := mz 3 (by decide)
  have z4 := mz 4 (by decide)
  have e2 : b (c A*(c A*y A)) = 0 := by rw [← mul_assoc,← sq,z2]
  have e3 : b (c A*(c A*(c A*y A))) = 0 := by convert z3 using 2; ring
  have e4 : b (c A*(c A*(c A*(c A*y A)))) = 0 := by convert z4 using 2; ring
  have aa : 4 ≤ finrank K S5 := by
    apply H.cost
    · exact ok _ ((hy A).mem (by decide)) (by simp) z0 z1
    · apply ok _ (emono _ (by decide : 3 ≤ 5) (nxtMem _ ((hy A).mem le_rfl))) (by intro u hu; simp [nxtVal,hu])
      all_goals simp only [nxt,mul_sub,mul_smul_comm,← mul_assoc,← sq,map_sub,map_smul,smul_eq_mul,z0,z1,z2];ring
    · apply ok _ (emono _ (by decide : 4 ≤ 5) (nxtMem _ (nxtMem _ ((hy A).mem le_rfl)))) (by intro u hu; simp [nxtVal,hu])
      all_goals simp only [nxt,mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul,z0,z1,e2,e3];ring
    · apply ok _ (nxtMem _ (nxtMem _ (nxtMem _ ((hy A).mem le_rfl)))) (by intro u hu; simp [nxtVal,hu])
      all_goals simp only [nxt,mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul,z0,z1,e2,e3,e4];ring
  have := h.bd
  omega
end RK79
