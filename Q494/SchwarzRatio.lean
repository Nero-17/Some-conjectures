import Mathlib

namespace Q494

theorem schwarz_ratio {K : Type*} [Field K] [CharZero K]
    (d : K →+ K) (mul : ∀ x y, d (x * y) = d x * y + x * d y)
    (P Q z v : K) (hz : d z ≠ 0)
    (hs : d (d (d z)) / d z - 3 / 2 * (d (d z) / d z)^2 =
      2 * Q - d P - P^2 / 2)
    (hv : 2 * d v = -(P + d (d z) / d z) * v) :
    d (d v) + P * d v + Q * v = 0 ∧
      d (d (v * z)) + P * d (v * z) + Q * (v * z) = 0 := by
  have hcancel := div_mul_cancel₀ (d (d z)) hz
  have hquot := congrArg d hcancel
  rw [mul] at hquot
  have hlog : d (d (d z) / d z) =
      d (d (d z)) / d z - (d (d z) / d z)^2 := by
    apply mul_right_cancel₀ hz
    rw [sub_mul, div_mul_cancel₀ _ hz, pow_two, mul_assoc, hcancel]
    exact eq_sub_iff_add_eq.mpr hquot
  have hd := congrArg d hv
  rw [two_mul, map_add, mul, map_neg, map_add, hlog] at hd
  have first : d (d v) + P * d v + Q * v = 0 := by
    linear_combination hd / 2 + (P - d (d z) / d z) / 4 * hv - v / 2 * hs
  refine ⟨first, ?_⟩
  rw [mul v z, map_add, mul (d v) z, mul v (d z)]
  have hcross : 2 * d v * d z + P * v * d z + v * d (d z) = 0 := by
    rw [hv, neg_mul, neg_mul, mul_right_comm (P + _) v (d z), add_mul, hcancel]
    ring
  linear_combination z * first + hcross

end Q494
