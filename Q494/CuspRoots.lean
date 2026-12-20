import Mathlib

namespace Q494

open Finset

variable {p : ℕ} {z : ℂ}

theorem cusp_root_filter (hz : IsPrimitiveRoot z p) (n : ℕ) :
    ∑ j ∈ range p, (z ^ j) ^ n = if p ∣ n then (p : ℂ) else 0 := by
  simp_rw [← pow_mul, Nat.mul_comm _ n, pow_mul]
  by_cases h : p ∣ n
  · simp [h, (hz.pow_eq_one_iff_dvd n).2 h]
  · have hn : z ^ n ≠ 1 := mt (hz.pow_eq_one_iff_dvd n).1 h
    rw [if_neg h, geom_sum_eq hn, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one]
    simp

theorem cusp_root_pole (hp : 1 < p) (hz : IsPrimitiveRoot z p) :
    ∑ j ∈ range p, (z ^ j)⁻¹ = 0 := by
  have h : z ≠ 1 := hz.ne_one hp
  have hi : z⁻¹ ≠ 1 := by simpa using h
  simp_rw [← inv_pow]
  rw [geom_sum_eq hi, inv_pow, hz.pow_eq_one]
  simp

theorem cusp_root_coeff (hz : IsPrimitiveRoot z p) (a : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ range p, a n * (z ^ j) ^ n =
      if p ∣ n then (p : ℂ) * a n else 0 := by
  rw [← mul_sum, cusp_root_filter hz]
  split <;> simp [mul_comm]

theorem cusp_root_series (hz : IsPrimitiveRoot z p) (a : ℕ → ℂ) :
    (∑ j ∈ range p, PowerSeries.mk (fun n => a n * (z ^ j) ^ n)) =
      (p : ℂ) • PowerSeries.mk (fun n => if p ∣ n then a (p * (n / p)) else 0) := by
  ext n
  simp only [map_sum, PowerSeries.coeff_mk, map_smul, smul_eq_mul, cusp_root_coeff hz]
  by_cases h : p ∣ n
  · simp [h, Nat.mul_div_cancel' h]
  · simp [h]

end Q494
