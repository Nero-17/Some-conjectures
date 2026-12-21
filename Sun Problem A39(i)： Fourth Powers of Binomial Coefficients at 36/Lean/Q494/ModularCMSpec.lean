import Mathlib

namespace Q494.Modular

theorem cm_cleared_values (p : ℕ) (b : ℕ → ℤ) (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (t trace : ℂ) (L : ℕ → ℂ) (ht : t = (36 : ℂ)⁻¹)
    (htrace : t^(p-1) * trace = ∑ n ∈ Finset.range p, (b n : ℂ) * t^n)
    (hL : ∀ j < p, t^(p-1) * L j = ∑ n ∈ Finset.range (N j), a j n * t^n) :
    trace = ((∑ n ∈ Finset.range p, b n * 36^(p-1-n) : ℤ) : ℂ) ∧
    ∀ j < p, L j = (36 : ℂ)^(p-1) *
      (∑ n ∈ Finset.range (N j), a j n * ((36 : ℂ)⁻¹)^n) := by
  subst t
  have cancel (x : ℂ) : x = (36 : ℂ)^(p-1) * (((36 : ℂ)⁻¹)^(p-1) * x) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (36 : ℂ) ≠ 0),
      one_pow, one_mul]
  constructor
  · rw [cancel trace, htrace, Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hnp : n ≤ p - 1 := by have := Finset.mem_range.mp hn; omega
    push_cast
    rw [inv_pow, mul_left_comm _ (b n : ℂ),
      ← pow_sub₀ (36 : ℂ) (by norm_num) hnp]
  · intro j hj
    rw [cancel (L j), hL j hj]

end Q494.Modular
