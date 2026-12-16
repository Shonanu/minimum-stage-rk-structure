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

lemma secondOff (h : Small A b) (D : Data A a l k) (d : K) :
    ∃ i, Off A i ∧ c A i ≠ d := by
  by_contra! hx
  have e : c A * gap A a l k - d • gap A a l k = 0 := by
    ext i
    by_cases hi : y A i = 0
    · by_cases n : c A i = 0
      · simp [gapVal,n]
      · simp [hx i ⟨hi,n⟩]
    · simp [gapVal,D.active i hi]
  let p := a • c A^4 + (l-d*a) • c A^3 + (k-d*l) • c A^2 - (d*k) • c A
  have hw : p ∈ W A b := by
    have ww := (W A b).sub_mem (rdata h.cy).2.1 ((W A b).smul_mem d (rwle h.cy))
    have ee : p = c A * (c A * y A) - d • (c A*y A) := by
      ext i
      have ei := congrFun e i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.zero_apply,gapVal,Kval] at ei
      simp only [p,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply]
      linear_combination ei
    exact ee.symm ▸ ww
  have hh := (W A b).add_mem ((W A b).smul_mem (35:K) hw)
    ((W A b).smul_mem a (radw h.ex h.ord))
  have eq := poly3 h.ex h.ord 0 (-35*d*k+4*a) (35*(k-d*l)-30*a) (35*(l-d*a)+60*a)
    (by
      convert hh using 1
      dsimp [p,rad]
      module)
  obtain ⟨_,h1,h2,h3⟩ := eq
  have an : a ≠ 0 := by
    intro he
    have ll : l = 0 := by linear_combination h3/35 + (d-60/35)*he
    have kk : k = 0 := by linear_combination h2/35 + d*ll + 30/35*he
    obtain ⟨s,_,_,ne,_⟩ := D.witness
    simp [Kval,he,ll,kk] at ne
  obtain ⟨s,ns,ps,ne,jj⟩ := D.witness
  apply noFactor ns ps ne jj (-35/a) (35*d/a) 0
  · ring
  · field_simp; linear_combination -h1
  · field_simp; linear_combination -h2
  · field_simp; linear_combination -h3
  · field_simp
    ring

lemma twoOff (h : Small A b) (D : Data A a l k) :
    ∃ i j, Two A i j := by
  obtain ⟨s,hs,_⟩ := secondOff h D 0
  obtain ⟨i,hi,pi'⟩ := first (p:=Off A) ⟨s,hs⟩
  obtain ⟨j,⟨hj,ne⟩,pj⟩ := first (secondOff h D (c A i))
  refine ⟨i,j,hi,hj,ne,?_,pi',fun u hu he => Classical.byContradiction fun eq => pj u hu ⟨he,eq⟩⟩
  by_contra! le
  exact le.eq_or_lt.elim (fun eq => ne (congrArg _ eq)) (fun lt => pi' j lt hj)

variable {x v' w t : Fin n}
lemma cover (H : Four A x v' w t) (h : Small A b) (m : Multi A) (D : Data A a l k)
    (u : Fin n) (hu : y A u ≠ 0) :
    c A u = c A x ∨ c A u = c A v' ∨ c A u = c A w ∨ c A u = c A t := by
  by_contra! ne
  obtain ⟨p,f,g,ee⟩ := h.quad m (radw h.ex h.ord)
  have rel (i : Fin n) (hi : y A i ≠ 0) :
      p*k+(p*l+f*k-4)*c A i+(p*a+f*l+g*k+30)*c A i^2+
      (f*a+g*l-60)*c A i^3+(g*a+35)*c A i^4 = 0 := by
    have hi' := ee i
    rw [radVal,D.active _ hi] at hi'
    unfold Kval P at hi'
    linear_combination -hi'
  obtain ⟨h0,h1,h2,h3,h4⟩ := coeff5 H.vx H.wx H.wv H.tx H.tv H.tw ne.1 ne.2.1 ne.2.2.1 ne.2.2.2
    (rel _ H.nx) (rel _ H.nv) (rel _ H.nw) (rel _ H.nt) (rel _ hu)
  obtain ⟨s,ns,ps,ne',jj⟩ := D.witness
  exact noFactor ns ps ne' jj g f p h0 h1 h2 h3 h4

lemma transfer (H : Four A x v' w t) (h : Small A b) (m : Multi A) (D : Data A a l k)
    {g : V K n} (same : ∀ i j, y A i ≠ 0 → y A j ≠ 0 → c A i = c A j → g i = g j)
    (z1 : g x = 0) (z2 : g v' = 0) (z3 : g w = 0) (z4 : g t = 0) :
    ∀ i, y A i ≠ 0 → g i = 0 := by
  intro i hi
  rcases cover H h m D i hi with e|e|e|e
  · exact (same _ _ hi H.nx e).trans z1
  · exact (same _ _ hi H.nv e).trans z2
  · exact (same _ _ hi H.nw e).trans z3
  · exact (same _ _ hi H.nt e).trans z4

lemma cubW (h : Small A b) (a l k p q' : K) :
    A (cub A a l k p q') - prim A a l k ∈ W A b := by
  have r := (R A b).add_mem ((R A b).smul_mem p h.y) ((R A b).smul_mem q' h.cy)
  convert (W A b).sub_mem ((W A b).add_mem ((W A b).add_mem
    ((W A b).smul_mem a (qw h.ex h.ord)) ((W A b).smul_mem l (rwle (zr h.ex h.ord))))
      ((W A b).smul_mem k (rwle h.y))) (rdata r).2.2 using 1
  unfold cub prim q z y
  simp only [map_sub,map_add,map_smul]
  module

lemma cubInt (h : Small A b) (m : Multi A) (hi : y A i = 0) (a l k p q' : K) :
    A (cub A a l k p q') i = Jval a l k (c A i) := by
  have e := h.zero m hi (cubW h a l k p q')
  rw [Pi.sub_apply,primVal] at e
  exact sub_eq_zero.mp e

lemma ACubSame (h : Small A b) (m : Multi A) (D : Data A a l k) (u v w p q' : K) :
    Same A (A (cub A u v w p q')) := by
  intro i j ni nj e
  obtain ⟨a',l',k',E⟩ := h.quad m (cubW h u v w p q')
  have ei := E i
  have ej := E j
  rw [Pi.sub_apply,primVal,D.active i ni,e] at ei
  rw [Pi.sub_apply,primVal,D.active j nj] at ej
  linear_combination ei - ej

lemma choosePair (h : Small A b) (m : Multi A) (D : Data A a l k) (T : Two A i j) :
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
  have ey : y A v = y A x := by rw [D.active _ vy,D.active _ xy,e]
  simp [e,ey,p,xy] at nv

lemma delayedRank (h : Small A b) (m : Multi A) (D : Two A i j) (H : Four A x v' w t)
    (hv : v ∈ E A 5) (e0 : v 0 = 0) (ei : v i = 0) (ej : v j = 0)
    (nn : diff A b (other (c A i) (c A j)) v ≠ 0) : 9 ≤ finrank K (E A 5) := by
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
  omega

lemma ell_cub (h : Small A b) (f a l k p r : K) :
    ell A b f (A (cub A a l k p r)) =
      a/4*LF f 4 + l/3*LF f 3 + k/2*LF f 2 := by
  have he := ell_w h.ord f (cubW h a l k p r)
  rw [map_sub] at he
  rw [sub_eq_zero.mp he]
  simp only [prim,map_add,map_smul,smul_eq_mul,
    ell_pow h.ord f 4 (by decide),ell_pow h.ord f 3 (by decide),ell_pow h.ord f 2 (by decide)]
  push_cast; rfl

lemma ell_nxt (h : Small A b) (f a l k d : K) :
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
lemma earlyRank (h : Small A b) (m : Multi A) (T : Two A i j) (H : Four A x v' w t)
    (mem : u ∈ E A 4) (hu : Before j u)
    (nn : ell A b (other (c A i) (c A j)) u ≠ 0) : 9 ≤ finrank K (E A 5) := by
  have he (l : Fin n) (le : l ≤ j) := h.ex l u (fun k hk => hu k (hk.trans_le le))
  apply delayedRank h m T H (Estep mem) (he 0 (Fin.zero_le _)) (he _ T.lt.le) (he _ le_rfl)
  intro e
  exact nn (by rw [ell_val,e,mul_zero])

lemma atLeastFour (h : Small A b) (m : Multi A) (D : Data A a l k) (T : Two A i j)
    (H : Four A x v' w t) (lx : x < i) (lv : v' < i) (lw : w < i) (lt : t < i) : 9 ≤ finrank K (E A 5) := by
  let d := c A i
  have hp := h.root m T.d.1 T.d.2
  have hq := Qeq hp (h.root m T.e.1 T.e.2) T.ne
  have g := gapPre D T
  have jz : Jval a l k d = 0 := (h.gapA m T.d.1 a l k).symm.trans (h.ex i _ g)
  have z (u : Fin n) (le : u < i) := h.ex u _ (fun r hr => g r (hr.trans le))
  have same : Same A (A (gap A a l k)) := by rw [gapCub];exact ACubSame h m D _ _ _ _ _
  have active := transfer H h m D same (z _ lx) (z _ lv) (z _ lw) (z _ lt)
  have p1 : Before j (A (gap A a l k)) := by
    intro u hu
    by_cases n : y A u = 0
    · rw [h.gapA m n]
      by_cases e : c A u = 0
      · simp [e,Jval]
      · rw [T.mid u hu ⟨n,e⟩]; exact jz
    · exact active _ n
  have p2 : Before j (nxt A d (gap A a l k)) := by
    intro u hu
    rw [nxtVal,gapVal]
    by_cases n : y A u = 0
    · by_cases e : c A u = 0
      · simp [e]
      · rw [T.mid u hu ⟨n,e⟩];simp [d]
    · rw [D.active _ n,sub_self,mul_zero,mul_zero]
  have mg : gap A a l k ∈ E A 3 := by rw [gapCub];exact cubMem _ _ _ _ _ _
  by_cases e1 : ell A b (other (c A i) (c A j)) (A (gap A a l k)) = 0
  · by_cases e2 : ell A b (other (c A i) (c A j)) (nxt A d (gap A a l k)) = 0
    · exfalso
      rw [gapCub,ell_cub h] at e1
      rw [ell_nxt h] at e2
      obtain ⟨rfl,rfl,rfl⟩ := twoObstructions T.d.2 hp hq jz e1 e2
      obtain ⟨_,_,_,hne,_⟩ := D.witness
      simp [Kval] at hne
    · exact earlyRank h m T H (nxtMem _ mg) p2 e2
  · exact earlyRank h m T H (Estep mg) p1 e1

/-- If only three active abscissae have appeared, two adjusted inputs
are proportional on the prefix. The first quadrature row fixes the ratio. -/
lemma threePre (few : ∀ x v w t, Four A x v w t → x < i → v < i → w < i → t < i → False) (h : Small A b) (m : Multi A) (D : Data A a l k) (T : Two A i j)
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

theorem multiRank (h : Small A b) (m : Multi A) : 9 ≤ finrank K (E A 5) := by
  obtain ⟨a,l,k,D⟩ := h.data m
  obtain ⟨i,j,T⟩ := twoOff h D
  by_cases many : ∃ x v w t, Four A x v w t ∧ x < i ∧ v < i ∧ w < i ∧ t < i
  · obtain ⟨x,v,w,t,H,lx,lv,lw,lt⟩ := many
    exact atLeastFour h m D T H lx lv lw lt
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
  have g (z : Fin n) (lz : z < i) : A F z = 0 :=
    h.ex z F (fun r hr => before r (hr.trans lz))
  have gt : A F t = 0 :=
    h.ex t F (fun z lz => Classical.byContradiction (fun nn => pt z lz ⟨lz.trans lt,nn⟩))
  have active := transfer H h m D (show Same A (A F) from ACubSame h m D _ _ _ _ _)
    (g x lx) (g v lv) (g w lw) gt
  have pre : Before j (A F) := by
    intro r hr
    by_cases he : y A r = 0
    · rw [intF _ he]
      by_cases ne : c A r = 0
      · simp [ne]
      · simp [T.mid r hr ⟨he,ne⟩,d]
    · exact active r he
  apply earlyRank h m T H (Estep (cubMem _ _ _ _ _ _)) pre
  intro z
  rw [ell_cub h] at z
  have pd := h.root m T.d.1 T.d.2
  apply ellNz pd (Qeq pd (h.root m T.e.1 T.e.2) T.ne)
  unfold g1 g2
  unfold d at z
  linear_combination 4*z
end RK79.Direct
