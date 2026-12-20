import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Q494

theorem schwarz_actual_invariant (u v w a b c p q r : ℂ)
    (h1 : u * p = a) (h2 : v * p^2 + u * q = b)
    (h3 : w * p^3 + 3 * v * p * q + u * r = c)
    (hp : p ≠ 0) (hg : 2 * p * r = 3 * q^2) :
    (3 / 2 * v^2 - w * u) / u^4 = (3 / 2 * b^2 - c * a) / a^4 := by
  have hn : 3 / 2 * b^2 - c * a = (3 / 2 * v^2 - w * u) * p^4 := by
    rw [← h1, ← h2, ← h3]
    linear_combination -(u^2 / 2) * hg
  rw [hn, ← h1, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 4 hp)]

end Q494
