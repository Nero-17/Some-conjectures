import Q494.T1SplitCusp

namespace Q494.Modular

theorem digit_trace_eval (p : ℕ) (a : ℕ → ℂ) (c : ℕ → ℤ)
    (hc : ∀ n < p, (c n : ℂ) = a n) :
    ((∑ n ∈ Finset.range p, c n * 36^(p-1-n) : ℤ) : ℂ) =
      (36 : ℂ)^(p-1) * (∑ n ∈ Finset.range p, a n * ((36 : ℂ)⁻¹)^n) := by
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hnp := Finset.mem_range.mp hn
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hc n hnp]
  have hp : (36 : ℂ)^(p-1) = (36 : ℂ)^(p-1-n) * (36 : ℂ)^n := by
    rw [← pow_add, Nat.sub_add_cancel (show n ≤ p-1 by omega)]
  rw [hp, inv_pow]
  have h36 : (36 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    _ = a n * (36 : ℂ)^(p-1-n) * ((36 : ℂ)^n * ((36 : ℂ)^n)⁻¹) := by
      rw [mul_inv_cancel₀ h36, mul_one]
    _ = _ := by ring

end Q494.Modular
