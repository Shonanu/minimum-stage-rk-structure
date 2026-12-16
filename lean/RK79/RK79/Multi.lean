module

public import RK79.Moments

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open Module Submodule
namespace RK79
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
variable {A : Op K n} {b : Wt K n} {u v : V K n} {r s : K} {i j : Fin n}
variable [NeZero n]

variable {a l k : K} {x v' w t : Fin n}
lemma inactiveBefore (T : Two A i j) (u : Fin n) (lt : u < i)
    (off : y A u = 0) : c A u = 0 :=
  Classical.byContradiction (fun hn => T.pre u lt ⟨off,hn⟩)

lemma gapPre (D : Data A a l k) (T : Two A i j) : Before i (gap A a l k) := by
  intro u hu
  rw [gapVal]
  by_cases he : y A u = 0
  · rw [inactiveBefore T u hu he,zero_mul]
  · rw [D.active _ he,sub_self,mul_zero]

lemma atLeastFour (h : Low A b) (m : Multi A) (D : Data A a l k) (T : Two A i j)
    (H : Four A x v' w t) (lx : x < i) (lv : v' < i) (lw : w < i) (lt : t < i) : False := by
  let d := c A i
  have hp := h.root m T.d.1 T.d.2
  have hq := Qeq hp (h.root m T.e.1 T.e.2) T.ne
  have g := gapPre D T
  have jz : Jval a l k d = 0 := (h.gapA m T.d.1 a l k).symm.trans (h.ex i _ g)
  have z (u : Fin n) (le : u < i) := h.ex u _ (fun r hr => g r (hr.trans le))
  have same : Same A (A (gap A a l k)) := by rw [gapCub];exact ACubSame h m D _ _ _ _ _
  have active := H.transfer h m D same (z _ lx) (z _ lv) (z _ lw) (z _ lt)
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
  have ez {u : V K n} := earlyZero (u:=u) h m T H
  have e1 := ez (Estep mg) p1
  have e2 := ez (nxtMem _ mg) p2
  rw [gapCub,ell_cub h] at e1
  rw [ell_nxt h] at e2
  obtain ⟨rfl,rfl,rfl⟩ := twoObstructions T.d.2 hp hq jz e1 e2
  obtain ⟨_,_,_,hne,_⟩ := D.witness
  simp [Kval] at hne

/-- If only three active abscissae have appeared, two adjusted inputs
are proportional on the prefix. The first quadrature row fixes the ratio. -/
lemma threePre (h : Low A b) (m : Multi A) (D : Data A a l k) (T : Two A i j)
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
      exact False.elim (atLeastFour h m D T (x:=x) (v':=v') (w:=r) (t:=z)
        ⟨nx,nv,ar,yz,ne,rx,rv,zx,zv,zr⟩ lx lv lr lz)
  have a0 := h.ex i _ prop
  simp [az,fn] at a0
  simpa [a0] using prop

theorem multiImpossible (h : Low A b) (m : Multi A) : False := by
  obtain ⟨a,l,k,D⟩ := h.data m
  obtain ⟨i,j,T⟩ := twoOff h D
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
  have before : Before i F := threePre h m D T nx nv ne lx lv fx fv sf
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
  have active := H.transfer h m D (show Same A (A F) from ACubSame h m D _ _ _ _ _)
    (g x lx) (g v lv) (g w lw) gt
  have pre : Before j (A F) := by
    intro r hr
    by_cases he : y A r = 0
    · rw [intF _ he]
      by_cases ne : c A r = 0
      · simp [ne]
      · simp [T.mid r hr ⟨he,ne⟩,d]
    · exact active r he
  have z := earlyZero h m T H
    (Estep (cubMem _ _ _ _ _ _)) pre
  rw [ell_cub h] at z
  have pd := h.root m T.d.1 T.d.2
  apply ellNz pd (Qeq pd (h.root m T.e.1 T.e.2) T.ne)
  unfold g1 g2
  unfold d at z
  linear_combination 4*z
end RK79
