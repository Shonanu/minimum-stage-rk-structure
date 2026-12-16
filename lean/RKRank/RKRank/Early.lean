module

public import RKRank.Rule

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79.Order8
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

variable {a l k : K} {x v' w t : Fin n}
lemma cubW (h : Thin A b) (a l k p q' : K) :
    A (cub A a l k p q') - prim A a l k ∈ W A b := by
  have r := (R A b).add_mem ((R A b).smul_mem p h.y) ((R A b).smul_mem q' h.cy)
  convert (W A b).sub_mem ((W A b).add_mem ((W A b).add_mem
    ((W A b).smul_mem a (qw h.ex h.ord)) ((W A b).smul_mem l (rwle (zr h.ex h.ord))))
      ((W A b).smul_mem k (rwle h.y))) (rdata r).2.2 using 1
  unfold cub prim q z y
  simp only [map_sub,map_add,map_smul]
  module

lemma cubInt (h : Thin A b) (m : Multi A) (hi : y A i = 0) (a l k p q' : K) :
    A (cub A a l k p q') i = Jval a l k (c A i) := by
  have e := h.zero m hi (cubW h a l k p q')
  rw [Pi.sub_apply,primVal] at e
  exact sub_eq_zero.mp e

lemma cubSame (D : Shape A b a l k) (u v w p q' : K) : Same A (cub A u v w p q') := by
  intro i j ni nj e
  rw [cubVal,cubVal,D.act i ni,D.act j nj,e]

lemma ACubSame (h : Thin A b) (m : Multi A) (D : Shape A b a l k) (u v w p q' : K) :
    Same A (A (cub A u v w p q')) := by
  intro i j ni nj e
  obtain ⟨a',l',k',E⟩ := h.quad m (cubW h u v w p q')
  have ei := E i
  have ej := E j
  rw [Pi.sub_apply,primVal,D.act i ni,e] at ei
  rw [Pi.sub_apply,primVal,D.act j nj] at ej
  linear_combination ei - ej

lemma choosePair (h : Thin A b) (m : Multi A) (D : Shape A b a l k) (T : Two A i j) :
    ∃ x v, x < i ∧ v < i ∧ y A x ≠ 0 ∧ y A v ≠ 0 ∧ c A v ≠ c A x := by
  have hn : A (c A) i ≠ 0 := by rw [int1 T.d.1]; exact div_ne_zero (pow_ne_zero _ T.d.2) (by norm_num)
  obtain ⟨x,hx,nx⟩ := needInput h.ex hn
  have xy : y A x ≠ 0 := fun he => T.pre x hx ⟨he,nx⟩
  let p := c A x / y A x
  obtain ⟨v,hv,nv⟩ := needInput h.ex (i := i) (v := c A - p • y A) (by
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      h.zero m T.d.1 (rdata h.y).2.2,mul_zero,sub_zero]; exact hn)
  have vy : y A v ≠ 0 := by
    intro e
    have ec : c A v = 0 := by by_contra ne; exact T.pre v hv ⟨e,ne⟩
    simp [ec,e] at nv
  refine ⟨x,v,hx,hv,xy,vy,?_⟩
  intro e
  have ey : y A v = y A x := by rw [D.act _ vy,D.act _ xy,e]
  simp [e,ey,p,xy] at nv


def early (A : Op K n) (j : Fin n) (x : Fin n) := y A x ≠ 0 ∧ x < j

structure Pack (A : Op K n) (j x v w t : Fin n) : Prop extends Four A x v w t where
  lx : x < j
  lv : v < j
  lw : w < j
  lt : t < j

lemma Pack.rich (p : Pack A j x v' w t) : Rich A (early A j) 4 :=
  ⟨x,⟨p.nx,p.lx⟩,v',⟨⟨p.nv,p.lv⟩,p.vx⟩,w,⟨⟨⟨p.nw,p.lw⟩,p.wx⟩,p.wv⟩,
    t,⟨⟨⟨⟨p.nt,p.lt⟩,p.tx⟩,p.tv⟩,p.tw⟩,trivial⟩

lemma Pack.glob (p : Pack A j x v' w t) : Rich A (Active A) 4 :=
  richMono p.rich (fun _ h => h.1)

lemma Pack.transfer (p : Pack A j x v' w t) (few : ¬ Rich A (early A j) 5)
    (same : Same A u) (z1 : u x = 0) (z2 : u v' = 0) (z3 : u w = 0) (z4 : u t = 0)
    (r : Fin n) (hr : r < j) (nr : y A r ≠ 0) : u r = 0 := by
  by_cases rx : c A r = c A x
  · exact (same _ _ nr p.nx rx).trans z1
  by_cases rv : c A r = c A v'
  · exact (same _ _ nr p.nv rv).trans z2
  by_cases rw' : c A r = c A w
  · exact (same _ _ nr p.nw rw').trans z3
  by_cases rt : c A r = c A t
  · exact (same _ _ nr p.nt rt).trans z4
  exact False.elim (few ⟨x,⟨p.nx,p.lx⟩,v',⟨⟨p.nv,p.lv⟩,p.vx⟩,w,⟨⟨⟨p.nw,p.lw⟩,p.wx⟩,p.wv⟩,
    t,⟨⟨⟨⟨p.nt,p.lt⟩,p.tx⟩,p.tv⟩,p.tw⟩,r,⟨⟨⟨⟨⟨nr,hr⟩,rx⟩,rv⟩,rw'⟩,rt⟩,trivial⟩)

def EarlyData (A : Op K n) (a l k : K) (i j : Fin n) :=
  (Jval a l k (c A i) = 0 ∧ Before j (A (gap A a l k)) ∧
    Before j (nxt A (c A i) (gap A a l k))) ∨
  ∃ p q' : K, Before j (A (cub A 1 (-3*c A i/2) (c A i^2/2) p q'))

lemma manyBefore (D : Shape A b a l k) (T : Two A i j)
    (H : Pack A i x v' w t) : Rich A (early A j) 4 ∧
      (¬ Rich A (early A j) 5 → EarlyData A a l k i j) := by
  refine ⟨richMono H.rich (fun _ z => ⟨z.1,z.2.trans T.lt⟩),fun few => Or.inl ?_⟩
  let h := D.toThin
  have m := D.multi
  let d := c A i
  have g : Before i (gap A a l k) := by
    intro u hu
    rw [gapVal]
    by_cases he : y A u = 0
    · rw [inactiveBefore T u hu he,zero_mul]
    · rw [D.act _ he,sub_self,mul_zero]
  have jz : Jval a l k d = 0 := (h.gapA m T.d.1 a l k).symm.trans (h.ex i _ g)
  have z (u : Fin n) (le : u < i) := h.ex u _ (fun r hr => g r (hr.trans le))
  have same : Same A (A (gap A a l k)) := by rw [gapCub];exact ACubSame h m D _ _ _ _ _
  have active := (show Pack A j x v' w t from ⟨H.toFour,H.lx.trans T.lt,H.lv.trans T.lt,H.lw.trans T.lt,H.lt.trans T.lt⟩).transfer few same (z _ H.lx) (z _ H.lv) (z _ H.lw) (z _ H.lt)
  have p1 : Before j (A (gap A a l k)) := by
    intro u hu
    by_cases n : y A u = 0
    · rw [h.gapA m n]
      by_cases e : c A u = 0
      · simp [e,Jval]
      · rw [T.mid u hu ⟨n,e⟩]; exact jz
    · exact active _ hu n
  have p2 : Before j (nxt A d (gap A a l k)) := by
    intro u hu
    rw [nxtVal,gapVal]
    by_cases n : y A u = 0
    · by_cases e : c A u = 0
      · simp [e]
      · rw [T.mid u hu ⟨n,e⟩];simp [d]
    · rw [D.act _ n,sub_self,mul_zero,mul_zero]


  exact ⟨jz,p1,p2⟩

lemma threePre (few : ∀ x v w t, Four A x v w t → x < i → v < i → w < i → t < i → False) (h : Thin A b) (m : Multi A) (D : Shape A b a l k) (T : Two A i j)
    (nx : y A x ≠ 0) (nv : y A v' ≠ 0) (ne : c A v' ≠ c A x)
    (lx : x < i) (lv : v' < i)
    (zX : u x = 0) (zV : u v' = 0) (same : Same A u)
    (zero : ∀ r, y A r = 0 → c A r = 0 → u r = 0)
    (az : A u i = 0) : Before i u := by
  obtain ⟨p,q',e1,e2⟩ := adjustTwo nx nv ne 0 0 1
  let F := cub A 0 0 1 p q'
  have fs : Same A F := cubSame D _ _ _ _ _
  have fn : A F i ≠ 0 := by
    dsimp [F];rw [cubInt h m T.d.1];simp [Jval,T.d.2]
  obtain ⟨r,lr,nr⟩ := needInput h.ex fn
  have ar : y A r ≠ 0 := by
    intro e
    simp [F,cubVal,e,inactiveBefore T r lr e] at nr
  have rx : c A r ≠ c A x := fun eq => nr ((fs _ _ ar nx eq).trans e1)
  have rv : c A r ≠ c A v' := fun eq => nr ((fs _ _ ar nv eq).trans e2)
  let α := u r / F r
  have prop : Before i (u-α • F) := by
    intro z lz
    by_cases yz : y A z = 0
    · have cz := inactiveBefore T z lz yz
      rw [Pi.sub_apply,zero _ yz cz]
      simp [F,cubVal,cz,yz]
    · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      by_cases zx : c A z = c A x
      · rw [same _ _ yz nx zx,fs _ _ yz nx zx,zX,show F x = 0 from e1];ring
      by_cases zv : c A z = c A v'
      · rw [same _ _ yz nv zv,zV,fs _ _ yz nv zv,show F v' = 0 from e2];ring
      by_cases zr : c A z = c A r
      · rw [same _ _ yz ar zr,fs _ _ yz ar zr]; simp [α,nr]
      exact False.elim (few x v' r z
        ⟨nx,nv,ar,yz,ne,rx,rv,zx,zv,zr⟩ lx lv lr lz)
  have a0 := h.ex i _ prop
  simp [az,fn] at a0
  simpa [a0] using prop


lemma earlyData (D : Shape A b a l k) (T : Two A i j) : Rich A (early A j) 4 ∧
    (¬ Rich A (early A j) 5 → EarlyData A a l k i j) := by
  let h := D.toThin
  have m := D.multi
  by_cases many : ∃ x v w t, Pack A i x v w t
  · obtain ⟨x,v,w,t,H⟩ := many
    exact manyBefore D T H
  have few : ∀ x v w t, Four A x v w t → x < i → v < i → w < i → t < i → False :=
    fun x v w t H lx lv lw lt => many ⟨x,v,w,t,H,lx,lv,lw,lt⟩
  obtain ⟨x,v,lx,lv,nx,nv,ne⟩ := choosePair h m D T
  obtain ⟨p,q',e1,e2⟩ := adjustTwo nx nv ne 0 0 1
  have fn : A (cub A 0 0 1 p q') i ≠ 0 := by
    rw [cubInt h m T.d.1];simp [Jval,T.d.2]
  obtain ⟨w,lw,nw'⟩ := needInput h.ex fn
  have nw : y A w ≠ 0 := by
    intro e
    simp [cubVal,e,inactiveBefore T w lw e] at nw'
  have fs := cubSame D 0 0 1 p q'
  have wx : c A w ≠ c A x := fun eq => nw' ((fs _ _ nw nx eq).trans e1)
  have wv : c A w ≠ c A v := fun eq => nw' ((fs _ _ nw nv eq).trans e2)
  let d := c A i
  let e := c A j
  obtain ⟨r,s,fx,fv⟩ := adjustTwo nx nv ne 1 (-3*d/2) (d^2/2)
  let F := cub A 1 (-3*d/2) (d^2/2) r s
  have intF (z : Fin n) (hz : y A z = 0) : A F z = (c A z)^2*(c A z-d)^2/4 := by
    dsimp [F];rw [cubInt h m hz]; unfold Jval; ring
  have sf : Same A F := cubSame D _ _ _ _ _
  have before : Before i F := threePre few h m D T nx nv ne lx lv fx fv sf
    (by intro u hu cu; simp [F,cubVal,hu,cu]) (by rw [intF _ T.d.1]; simp [d])
  have en : A F j ≠ 0 := by rw [intF _ T.e.1]; simp [d,T.e.2,sub_ne_zero.mpr T.ne]
  obtain ⟨u,lu,nu⟩ := needInput h.ex en
  obtain ⟨t,⟨lt,nt'⟩,pt⟩ := first (p := fun l => l < j ∧ F l ≠ 0) ⟨u,lu,nu⟩
  have nt : y A t ≠ 0 := by
    intro eq
    apply nt'
    dsimp only [F]; rw [cubVal]
    by_cases ct : c A t = 0
    · simp [eq,ct]
    · rw [T.mid _ lt ⟨eq,ct⟩,eq]; unfold Kval d; ring
  have tt (z : Fin n) (lz : z < i) (nz : y A z ≠ 0) :
      c A t ≠ c A z := fun he => nt' ((sf _ _ nt nz he).trans (before _ lz))
  have H : Four A x v w t := ⟨nx,nv,nw,nt,ne,wx,wv,tt x lx nx,tt v lv nv,tt w lw nw⟩
  have pk : Pack A j x v w t := ⟨H,lx.trans T.lt,lv.trans T.lt,lw.trans T.lt,lt⟩
  refine ⟨pk.rich,fun sm => Or.inr ⟨r,s,?_⟩⟩
  have g (z : Fin n) (lz : z < i) : A F z = 0 :=
    h.ex z F (fun r hr => before r (hr.trans lz))
  have gt : A F t = 0 :=
    h.ex t F (fun z lz => Classical.byContradiction (fun nn => pt z lz ⟨lz.trans lt,nn⟩))
  have active := pk.transfer sm (show Same A (A F) from ACubSame h m D _ _ _ _ _)
    (g x lx) (g v lv) (g w lw) gt
  have pre : Before j (A F) := by
    intro r hr
    by_cases he : y A r = 0
    · rw [intF _ he]
      by_cases ne : c A r = 0
      · simp [ne]
      · simp [T.mid r hr ⟨he,ne⟩,d]
    · exact active r hr he


  exact pre
end RK79.Order8

