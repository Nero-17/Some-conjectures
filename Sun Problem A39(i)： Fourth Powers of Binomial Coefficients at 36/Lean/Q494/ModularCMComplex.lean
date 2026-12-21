import Q494.ModularCMCoeffs

namespace Q494.Modular
open Polynomial

theorem cm_complex_product {p : ℕ} [NeZero p]
    (r : Option (ZMod p) → ℂ) (A : ℕ → ℂ) (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (t : ℂ) (ht : t = (36 : ℂ)⁻¹)
    (htrace : t^(p-1) * (∑ i, r i) = ∑ n ∈ Finset.range p, A n * t^n)
    (hL : ∀ j < p, t^(p-1) * (∏ i, (X - C (r i))).coeff j =
      ∑ n ∈ Finset.range (N j), a j n * t^n) :
    (∏ i, (X - C (r i))) =
      X^(p+1) - C ((36 : ℂ)^(p-1) * (∑ n ∈ Finset.range p, A n * ((36 : ℂ)⁻¹)^n)) * X^p +
      ∑ i ∈ Finset.range p, C ((36 : ℂ)^(p-1) *
        (∑ n ∈ Finset.range (N i), a i n * ((36 : ℂ)⁻¹)^n)) * X^i := by
  subst t
  have cancel (x y : ℂ) (h : ((36 : ℂ)⁻¹)^(p-1) * x = y) :
      x = (36 : ℂ)^(p-1) * y := by
    rw [← h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (36 : ℂ) ≠ 0),
      one_pow, one_mul]
  exact cm_product_coefficients r
    (fun j => (36 : ℂ)^(p-1) * (∑ n ∈ Finset.range (N j), a j n * ((36 : ℂ)⁻¹)^n))
    _ (fun j hj => cancel _ _ (hL j hj)) (cancel _ _ htrace)

end Q494.Modular
