import Mathlib.Tactic.LinearCombination

namespace Q494

theorem schwarz_product {K : Type*} [Field K] (d : K →+ K)
    (mul : ∀ x y, d (x * y) = d x * y + x * d y) (P Q v w : K)
    (hv : d (d v) + P * d v + Q * v = 0)
    (hw : d (d w) + P * d w + Q * w = 0) :
    d (d (d (v * w))) + 3 * P * d (d (v * w)) +
      (d P + 4 * Q + 2 * P ^ 2) * d (v * w) +
      (2 * d Q + 4 * P * Q) * (v * w) = 0 := by
  have dhv := congrArg d hv
  have dhw := congrArg d hw
  simp only [map_add, map_zero, mul] at dhv dhw ⊢
  linear_combination w * dhv + v * dhw +
    (3 * d w + 2 * P * w) * hv + (3 * d v + 2 * P * v) * hw

end Q494
