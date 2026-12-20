import Mathlib
import Q494.T1Full

namespace Q494

/-- Frozen split-branch interface. The paper-specific trace computation supplies
`htrace`; this theorem records the exact arithmetic handoff to the target. -/
theorem split_branch_mod_p_sq {p x y t : ℤ}
    (hp : p = 10 * x^2 + 3 * y^2)
    (htrace : t = 12 * y^2 - 2 * p)
    (hunit : p^2 ∣ x - t) :
    p^2 ∣ x - (-(40 * x^2 - 2 * p)) := by
  rw [g10_trace_identity_full hp]
  simpa [htrace] using hunit

/-- Frozen inert-branch interface. The coefficient computation is intentionally
an explicit premise, so no unproved modular-form step is hidden. -/
theorem inert_branch_mod_p_sq {p x t : ℤ} {n : ℕ}
    (coeff : Fin n → ℤ) (powterm : Fin n → ℤ)
    (hroot : x - t + ∑ i, coeff i * powterm i = 0)
    (hcoeff : ∀ i, p^2 ∣ coeff i) :
    p^2 ∣ x - t :=
  unit_root_to_trace_mod_p_sq_of_coefficients coeff powterm hroot hcoeff

/-- Determinant-31 arithmetic core used by the CM correspondence branch. -/
def det31Matrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, -3; 10, 1]

theorem det31Matrix_det : Matrix.det det31Matrix = 31 := by
  decide +kernel

theorem determinant31_nonzero : (Matrix.det det31Matrix : ℤ) ≠ 0 := by
  norm_num [det31Matrix_det]

/- The four split rows reduce to one arithmetic handoff once the
   paper-specific CM trace and unit-root congruence have been supplied. -/
theorem split_rows_arithmetic {p x y u t g chi : ℤ}
    (hp : p = g * x^2 + (30 / g) * y^2)
    (htrace : t = chi * (4 * g * x^2 - 2 * p))
    (hunit : p^2 ∣ u - t) :
    p^2 ∣ u - chi * (4 * g * x^2 - 2 * p) := by
  simpa [htrace] using hunit

end Q494
