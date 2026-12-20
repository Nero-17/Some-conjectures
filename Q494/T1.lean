import Mathlib
import Q494.Defs

namespace Q494

def U (p : ℕ) : ℤ := Finset.sum (Finset.range p) S

theorem g10_trace_identity {p x y : ℤ}
    (hp : p = 10 * x^2 + 3 * y^2) :
    -(40 * x^2 - 2 * p) = 12 * y^2 - 2 * p := by
  nlinarith

theorem U_three : U 3 = 1911 := by
  norm_num [U, S, Finset.sum_range_succ, Nat.choose]

theorem U_five : U 5 = 15468845 := by
  norm_num [U, S, Finset.sum_range_succ, Nat.choose]

theorem U_seven : U 7 = 174707360611 := by
  norm_num [U, S, Finset.sum_range_succ, Nat.choose]

theorem U_three_mod_nine : (9 : ℤ) ∣ U 3 - 3 := by
  norm_num [U, S, Finset.sum_range_succ, Nat.choose]

theorem U_five_mod_twentyfive : (25 : ℤ) ∣ U 5 - 20 := by
  norm_num [U, S, Finset.sum_range_succ, Nat.choose]

theorem U_seven_mod_fortynine : (49 : ℤ) ∣ U 7 := by
  norm_num [U, S, Finset.sum_range_succ, Nat.choose]

end Q494

