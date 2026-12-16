module

public import RK79.Pair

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

def lastRoot (t : K) := (-39+241*t-210*t^2)/19
def coefficient (t : K) := 3-35*t/2+245*t^2/12
def M (x t w m : K) :=
  1/(m+5)-(x+t+w)/(m+4)+(x*t+x*w+t*w)/(m+3)-x*t*w/(m+2)
def moment (t m : K) := M (t/2) t (lastRoot t) m

lemma uniqueLast {t u : K} (hp : P t = 0) (nx : u ≠ t/2) (nt : u ≠ t)
    (rel : u*(u-t)^2*P (t/2) = (t/2)^3*P u) : u = lastRoot t := by
  have nc : 15*t^2-15*t+4 ≠ 0 := by
    intro hz
    unfold P at hp
    apply one_ne_zero (α := K)
    linear_combination (225/76 - 585*t/76)*hp + (-1365*t^2/76 + 375*t/19 - 103/38)*hz
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero nc (sub_ne_zero.mpr nx)) (sub_ne_zero.mpr nt))
  unfold P at hp rel
  unfold lastRoot
  linear_combination rel - (45*t^3/19 - 1061*t^2*u/152 - 39*t^2/38 + 341*t*u^2/76 + 117*t*u/38 - 39*u^2/19)*hp

lemma coefficient_ne {t : K} (hp : P t = 0) : coefficient t ≠ 0 := by
  intro hz
  unfold P at hp
  unfold coefficient at hz
  apply one_ne_zero (α := K)
  linear_combination (5145*t/152 - 245/19)*hp + (2205*t^2/38 - 1365*t/19 + 333/19)*hz

lemma moment_ne {t : K} (hp : P t = 0) : moment t 0 ≠ 0 := by
  intro hz
  unfold P at hp
  unfold moment M lastRoot at hz
  apply one_ne_zero (α := K)
  linear_combination (-6090525*t^3/95456 + 25520805*t^2/190912 - 15339495*t/190912 + 4702727/381824)*hp + (-2030175*t^2/2512 + 671775*t/1256 - 85005/1256)*hz

lemma minor_ne {t : K} (hp : P t = 0) :
    moment t 0 * moment t 2 - moment t 1 * moment t 1 ≠ 0 := by
  intro hz
  unfold P at hp
  unfold moment M lastRoot at hz
  apply one_ne_zero (α := K)
  linear_combination (924791240625*t^7/8898289 - 4603411605625*t^6/8898289 + 5835949203875*t^5/5619972 - 6187107292625*t^4/5619972 + 47734198280545*t^3/71186312 - 50303466220295*t^2/213558936 + 9426451000895*t/213558936 - 120968914841/35593156)*hp + (211380855000*t^2/24649 - 168435078000*t/24649 + 26380998000/24649)*hz

lemma solve0 {t : K} (hp : P t = 0) :
    coefficient t * (moment t 1 - lastRoot t * moment t 0) = moment t 0 - moment t 1 := by
  unfold P at hp
  unfold moment M coefficient lastRoot
  linear_combination (-25725*t^5/1444 + 245*t^4/4 - 1382087*t^3/17328 + 158920*t^2/3249 - 2424281*t/173280 + 64841/43320)*hp

lemma solve1 {t : K} (hp : P t = 0) :
    coefficient t * (moment t 2 - lastRoot t * moment t 1) = (moment t 0 - moment t 2)/2 := by
  unfold P at hp
  unfold moment M coefficient lastRoot
  linear_combination (-8575*t^5/722 + 379505*t^4/8664 - 1559467*t^3/25992 + 1322051*t^2/34656 - 194173*t/17328 + 14137/11552)*hp
end Single
end RK79
