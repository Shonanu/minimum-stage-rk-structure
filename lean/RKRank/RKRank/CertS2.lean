module
public import RK79.Basic
@[expose] public section
namespace RK79.Order8
set_option maxRecDepth 16000
set_option maxHeartbeats 100000000
variable {K : Type} [Field K] [CharZero K]

/-- Rational cofactor certificate checked in an arbitrary characteristic-zero field. -/
lemma certS2 (x : K)
    (h0 : 112*x^3 - 84*x^2 + 18*x - 1 = 0)
    (h1 : 658560*x^8 - 1583680*x^7 + 1661688*x^6 - 994840*x^5 + 372316*x^4 - 89376*x^3 + 13474*x^2 - 1170*x + 45 = 0)
    : False := by
  apply one_ne_zero (α := K)
  linear_combination
    (388111360*x^7/79 - 852678400*x^6/79 + 7187577152*x^5/711 - 3728145904*x^4/711 + 1160000072*x^3/711 - 217350784*x^2/711 + 2536178*x/79 - 115959/79) * h0 +
    (-198016*x^2/237 + 322112*x/711 - 23176/711) * h1
end RK79.Order8
