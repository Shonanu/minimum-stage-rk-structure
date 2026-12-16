module
public import RK79.Basic
@[expose] public section
namespace RK79.Order8
set_option maxRecDepth 16000
set_option maxHeartbeats 100000000
variable {K : Type} [Field K] [CharZero K]

/-- Rational cofactor certificate checked in an arbitrary characteristic-zero field. -/
lemma certM3 (d z : K)
    (h0 : 14*d^3 - 21*d^2 + 9*d - 1 = 0)
    (h1 : 14*d^2 + 14*d*z - 21*d + 14*z^2 - 21*z + 9 = 0)
    (h2 : 294*d^3*z^2 - 420*d^3*z + 154*d^3 - 630*d^2*z^2 + 896*d^2*z - 322*d^2 + 420*d*z^2 - 602*d*z + 216*d - 84*z^2 + 123*z - 45 = 0)
    : False := by
  apply one_ne_zero (α := K)
  linear_combination
    (6860*d*z^4 - 14602*d*z^3 + 35854*d*z^2/3 - 12208*d*z/3 + 376*d - 4900*z^4 + 34034*z^3/3 - 28490*z^2/3 + 3198*z - 307) * h0 +
    (-910*d^2*z^2 + 714*d^2*z - 68*d^2 + 980*d*z^2 - 2342*d*z/3 + 265*d/3 - 210*z^2 + 493*z/3 - 52/3) * h1 +
    (-980*d*z^2/3 + 686*d*z/3 - 28*d + 70*z^2/3 - 21*z + 10/3) * h2
end RK79.Order8
