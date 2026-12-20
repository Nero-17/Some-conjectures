import Mathlib
import Q494.T1Full
namespace Q494
 theorem split_branch_bridge_isolated {p x y t : ℤ}
    (hp : p = 10 * x^2 + 3 * y^2)
    (htrace : t = 12 * y^2 - 2 * p)
    (hunit : p^2 ∣ x - t) :
    p^2 ∣ x - (-(40 * x^2 - 2 * p)) := by
  have hid : -(40 * x^2 - 2 * p) = 12 * y^2 - 2 * p := by nlinarith [hp]
  rw [hid]
  rw [← htrace]
  exact hunit

 theorem unit_root_trace_bridge_isolated {p x t r : ℤ}
    (hroot : x - t + r = 0) (hrem : p^2 ∣ r) : p^2 ∣ x - t := by
  have hx : x - t = -r := by linarith
  rw [hx]
  exact dvd_neg.mpr hrem
end Q494
