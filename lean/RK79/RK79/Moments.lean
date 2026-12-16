module

public import RK79.Delay
public import RK79.Cubic

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

def ell (A : Op K n) (b : Wt K n) (f : K) : Wt K n :=
  (2 : K) • (diff A b f).comp A

lemma ell_val (A : Op K n) (b : Wt K n) (f : K) (u : V K n) :
    ell A b f u = 2 * diff A b f (A u) := rfl

lemma ell_mem (hb : Seven A b) (f : K) (hu : u ∈ E A 4) :
    ell A b f u = (1-2*f)*b u + 2*f*b (c A*u)-b (c A^2*u) := by
  rw [ell_val,diff_val,hb.d0 (emono _ (by decide : 4 ≤ 5) hu),hb.d1 hu]
  ring

lemma ell_w (hb : Seven A b) (f : K) (hu : u ∈ W A b) : ell A b f u = 0 := by
  obtain ⟨e,_,n,n',n''⟩ := wdata hu
  simp [ell_mem hb f e,n,n',n'']

lemma ell_pow (hb : Seven A b) (f : K) (m : ℕ) (hm : m ≤ 4) :
    ell A b f (c A^m) = LF f m := by
  rw [ell_mem hb f ((hpow A m).mem hm),← pow_succ',← pow_add,
    hb.mom m (by omega),hb.mom (m+1) (by omega),hb.mom (2+m) (by omega)]
  unfold LF; push_cast
  ring

lemma ell_cub (h : Low A b) (f a l k p r : K) :
    ell A b f (A (cub A a l k p r)) =
      a/4*LF f 4 + l/3*LF f 3 + k/2*LF f 2 := by
  have he := ell_w h.ord f (cubW h a l k p r)
  rw [map_sub] at he
  rw [sub_eq_zero.mp he]
  simp only [prim,map_add,map_smul,smul_eq_mul,
    ell_pow h.ord f 4 (by decide),ell_pow h.ord f 3 (by decide),ell_pow h.ord f 2 (by decide)]
  push_cast; rfl

lemma gapCub (A : Op K n) (a l k : K) : gap A a l k = cub A a l k 0 1 := by
  simp [gap,cub]

lemma ell_nxt (h : Low A b) (f a l k d : K) :
    ell A b f (nxt A d (gap A a l k)) =
     a*LF f 4 + (l-d*a)*LF f 3+(k-d*l)*LF f 2-d*k*LF f 1 := by
  have h1 := ell_w h.ord f (rdata h.cy).2.1
  have h2 := ell_w h.ord f (rwle h.cy)
  have h3 : ell A b f (c A) = LF f 1 := by simpa using ell_pow h.ord f 1 (by decide)
  have q : c A * c A ^ 3 = c A^4 := by ring
  have p : c A * c A ^ 2 = c A^3 := by ring
  simp only [nxt,gap,mul_add,mul_sub,mul_smul_comm,q,p,← sq,map_sub,map_add,map_smul,smul_eq_mul,
    h1,h2,h3,ell_pow h.ord f 4 (by decide),ell_pow h.ord f 3 (by decide),ell_pow h.ord f 2 (by decide)]
  push_cast;ring

variable {x v' w t : Fin n}
lemma earlyZero (h : Low A b) (m : Multi A) (T : Two A i j) (H : Four A x v' w t)
    (mem : u ∈ E A 4) (hu : Before j u) : ell A b (other (c A i) (c A j)) u = 0 := by
  have he (l : Fin n) (le : l ≤ j) := h.ex l u (fun k hk => hu k (hk.trans_le le))
  rw [ell_val,delayed h m T H (Estep mem) (he 0 (Fin.zero_le _)) (he _ T.lt.le) (he _ le_rfl),mul_zero]

lemma twoObstructions {d e a l k : K} (dn : d ≠ 0) (hp : P d = 0) (hq : Q d e = 0)
    (i1 : Jval a l k d = 0)
    (i2 : a/4*LF (other d e) 4 + l/3*LF (other d e) 3 + k/2*LF (other d e) 2 = 0)
    (i3 : a*LF (other d e) 4 + (l-d*a)*LF (other d e) 3+(k-d*l)*LF (other d e) 2 -
          d*k*LF (other d e) 1 = 0) : a = 0 ∧ l = 0 ∧ k = 0 := by
  let f := other d e
  let u := a/4
  let v := l/3+d*a/4
  have kv : k/2 + d*v = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 dn)
    unfold Jval at i1
    dsimp [v];linear_combination i1
  have r1 : u*g1 d f + v*g2 d f = 0 := by
    unfold g1 g2 u v f
    unfold v at kv
    linear_combination i2 - LF (other d e) 2 * kv
  have r2 : u*h1 d f + v*h2 d f = 0 := by
    unfold h1 h2 u v f
    unfold v at kv
    linear_combination i3 - 2*(LF (other d e) 2 - d*LF (other d e) 1)*kv
  have uu : u = 0 := by
    apply mul_left_cancel₀ (detNz hp hq)
    dsimp [f] at *
    linear_combination h2 d (other d e)*r1 - g2 d (other d e)*r2
  have vv : v = 0 := by
    apply mul_left_cancel₀ (detNz hp hq)
    dsimp [f] at *
    linear_combination g1 d (other d e)*r2 - h1 d (other d e)*r1
  unfold u at uu
  unfold v at vv kv
  exact ⟨by linear_combination 4*uu,by linear_combination 3*vv - 3*d*uu,
    by linear_combination 2*kv-2*d*vv⟩
end RK79
