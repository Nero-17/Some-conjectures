import Mathlib

namespace Q494

open PowerSeries

/-- Triangular comparison for a polynomial in the integral cusp parameter.
The additive subgroup may be the integers or their multiples by p². -/
theorem modular_triangular (u : PowerSeries ℤ) (hu : constantCoeff u = 1)
    (a : ℕ → ℂ) (N : ℕ) (S : AddSubgroup ℂ)
    (h : ∀ n < N, coeff n (∑ i ∈ Finset.range N,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) u) ^ i) ∈ S) :
    ∀ n < N, a n ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hs := h n hn
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn)] at hs
    have hd : coeff n (C (a n) *
        (X * PowerSeries.map (Int.castRingHom ℂ) u) ^ n) = a n := by
      rw [coeff_C_mul, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        ← map_pow, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply,
        map_pow, hu, one_pow, map_one, mul_one]
    rw [hd] at hs
    refine (S.add_mem_cancel_right ?_).mp hs
    apply S.sum_mem
    intro i hi
    rw [coeff_C_mul, mul_pow, coeff_X_pow_mul']
    split
    · rename_i hil
      have hai := ih i (lt_of_le_of_ne hil (Finset.mem_erase.mp hi).1)
        (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
      rw [← map_pow, PowerSeries.coeff_map, mul_comm]
      have hz := S.zsmul_mem hai (coeff (n - i) (u ^ i))
      rw [zsmul_eq_mul] at hz
      exact hz
    · rw [mul_zero]
      exact S.zero_mem

end Q494
