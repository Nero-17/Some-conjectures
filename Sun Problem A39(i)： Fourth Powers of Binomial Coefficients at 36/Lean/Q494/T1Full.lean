import Mathlib
import Q494.T1

namespace Q494

/- The unit-root to trace step after division by the unit root.  The
   polynomial-specific work supplies the divisibility of the remainder. -/
theorem unit_root_to_trace_mod_p_sq {p x t r : ℤ}
    (hroot : x - t + r = 0) (hrem : p ^ 2 ∣ r) : p ^ 2 ∣ x - t := by
  have h : x - t = -r := by linarith
  rw [h]
  exact dvd_neg.mpr hrem

theorem unit_root_to_trace_mod_p_sq_of_coefficients {p x t : ℤ} {n : ℕ}
    (coeff : Fin n → ℤ) (powterm : Fin n → ℤ)
    (hroot : x - t + ∑ i, coeff i * powterm i = 0)
    (hcoeff : ∀ i, p ^ 2 ∣ coeff i) : p ^ 2 ∣ x - t := by
  apply unit_root_to_trace_mod_p_sq hroot
  have hsum : p ^ 2 ∣ ∑ i, coeff i * powterm i := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_left (hcoeff i) _
  exact hsum

theorem g10_trace_identity_full {p x y : ℤ}
    (hp : p = 10 * x^2 + 3 * y^2) :
    -(40 * x^2 - 2 * p) = 12 * y^2 - 2 * p := by
  nlinarith

theorem small_prime_join :
    (U 3 = 1911 ∧ (9 : ℤ) ∣ U 3 - 3) ∧
    (U 5 = 15468845 ∧ (25 : ℤ) ∣ U 5 - 20) ∧
    (U 7 = 174707360611 ∧ (49 : ℤ) ∣ U 7) := by
  exact ⟨⟨U_three, U_three_mod_nine⟩,
    ⟨U_five, U_five_mod_twentyfive⟩,
    ⟨U_seven, U_seven_mod_fortynine⟩⟩

/- Export the verified finite instances as one project-level interface.  This
   is used by the coverage audit and keeps the concrete rows connected to the
   T1 namespace without introducing a conditional premise. -/
theorem t1_verified_small_prime_instances :
    (U 3 = 1911 ∧ (9 : ℤ) ∣ U 3 - 3) ∧
    (U 5 = 15468845 ∧ (25 : ℤ) ∣ U 5 - 20) ∧
    (U 7 = 174707360611 ∧ (49 : ℤ) ∣ U 7) := by
  exact small_prime_join

theorem t1_g10_trace_instance {p x y : ℤ}
    (hp : p = 10 * x^2 + 3 * y^2) :
    -(40 * x^2 - 2 * p) = 12 * y^2 - 2 * p := by
  exact g10_trace_identity_full hp

end Q494
