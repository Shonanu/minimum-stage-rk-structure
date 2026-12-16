module
public import RK79.Basic
@[expose] public section
namespace RK79.Order8
set_option maxRecDepth 16000
set_option maxHeartbeats 100000000
variable {K : Type} [Field K] [CharZero K]

/-- Rational cofactor certificate checked in an arbitrary characteristic-zero field. -/
lemma certM2 (d z : K)
    (h0 : 14*d^3 - 21*d^2 + 9*d - 1 = 0)
    (h1 : 14*d^2 + 14*d*z - 21*d + 14*z^2 - 21*z + 9 = 0)
    (h2 : 42*d^2*z - 28*d^2 - 42*d*z + 30*d + 12*z - 9 = 0)
    : False := by
  apply one_ne_zero (α := K)
  linear_combination
    (441*d*z/5 - 252*d/5 - 882*z^3/5 + 1911*z^2/5 - 1323*z/5 + 238/5) * h0 +
    (-441*d^2*z/5 + 252*d^2/5 + 63*d*z - 126*d/5 - 63*z/5 + 6/5) * h1 +
    (294*d*z^2/5 - 294*d*z/5 + 56*d/5 + 42*z/5 - 21/5) * h2
end RK79.Order8
