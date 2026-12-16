module
public import RK79.Basic
@[expose] public section
namespace RK79.Order8
set_option maxRecDepth 16000
set_option maxHeartbeats 100000000
variable {K : Type} [Field K] [CharZero K]

/-- Rational cofactor certificate checked in an arbitrary characteristic-zero field. -/
lemma certS1 (x : K)
    (h0 : 112*x^3 - 84*x^2 + 18*x - 1 = 0)
    (h1 : 658560*x^10 - 1928640*x^9 + 2399040*x^8 - 1664208*x^7 + 708624*x^6 - 191856*x^5 + 33072*x^4 - 3528*x^3 + 216*x^2 - 6*x = 0)
    : False := by
  apply one_ne_zero (α := K)
  linear_combination
    (40040448*x^9 - 531953408*x^8/5 + 586946304*x^7/5 - 351499456*x^6/5 + 623844032*x^5/25 - 134419824*x^4/25 + 17300504*x^3/25 - 1250192*x^2/25 + 41518*x/25 - 1) * h0 +
    (-34048*x^2/5 + 244384*x/75 - 20984/75) * h1
end RK79.Order8
