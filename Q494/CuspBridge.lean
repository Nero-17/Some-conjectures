import Q494.DigitSeriesDefs

namespace Q494
open PowerSeries

variable {R : Type*} [CommRing R]

theorem cusp_trace_clear {p : ℕ} {r P D F V E : R}
    (hr : r ^ 2 = 0) (hV : IsUnit V)
    (htrace : P * (V ^ p * D) = F * V ^ p + r ^ 3 * E) :
    P * D = F := by
  apply (hV.pow p).mul_left_cancel
  rw [show r ^ 3 = 0 by rw [pow_succ, hr, zero_mul], zero_mul, add_zero] at htrace
  linear_combination htrace

theorem cusp_trace_low {p : ℕ} {r : R} {P D F G V U L M N : PowerSeries R}
    (htrace : P * D = F)
    (hden : V ^ p * D = 1 + X ^ p * L)
    (hexp : V ^ p = 1 - C r * U + X ^ p * M)
    (hlog : F * U = G + X ^ p * N) :
    P - (F - C r * G) = X ^ p * (F * M - P * L - C r * N) := by
  linear_combination V ^ p * htrace - P * hden + F * hexp - C r * hlog

theorem cusp_trace_prefix {p : ℕ} {r : R} {P D V U L M N : PowerSeries R}
    (f g : ℕ → R)
    (hdeg : ∀ k, p ≤ k → coeff k P = 0)
    (htrace : P * D = PowerSeries.mk f)
    (hden : V ^ p * D = 1 + X ^ p * L)
    (hexp : V ^ p = 1 - C r * U + X ^ p * M)
    (hlog : PowerSeries.mk f * U = PowerSeries.mk g + X ^ p * N) :
    P = digitPrefix p f - C r * digitPrefix p g := by
  have h := cusp_trace_low htrace hden hexp hlog
  ext k
  by_cases hk : k < p
  · have hd : X ^ p ∣ P - (PowerSeries.mk f - C r * PowerSeries.mk g) := ⟨_, h⟩
    have he := PowerSeries.X_pow_dvd_iff.mp hd k hk
    rw [map_sub, map_sub, coeff_C_mul, coeff_mk, coeff_mk, sub_eq_zero] at he
    simpa [digitPrefix, coeff_C_mul, hk] using he
  · simp [digitPrefix, coeff_C_mul, hk, hdeg k (Nat.le_of_not_gt hk)]

theorem cusp_trace_full {p : ℕ} {P D V U L M N E : PowerSeries R}
    (f g : ℕ → R) (hp : (p : PowerSeries R) ^ 2 = 0)
    (hu : IsUnit V) (hdeg : ∀ k, p ≤ k → coeff k P = 0)
    (htrace : P * (V ^ p * D) = PowerSeries.mk f * V ^ p + (p : PowerSeries R) ^ 3 * E)
    (hden : V ^ p * D = 1 + X ^ p * L)
    (hexp : V ^ p = 1 - (p : PowerSeries R) * U + X ^ p * M)
    (hlog : PowerSeries.mk f * U = PowerSeries.mk g + X ^ p * N) :
    (digitPrefix p f - (p : PowerSeries R) * digitPrefix p g) * D = PowerSeries.mk f := by
  have h := cusp_trace_clear hp hu htrace
  rw [← map_natCast (PowerSeries.C (R := R)) p] at hexp ⊢
  rw [← cusp_trace_prefix f g hdeg h hden hexp hlog]
  exact h

end Q494


