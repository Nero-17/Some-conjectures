import Q494.Newton

namespace Q494.Eta

theorem diagonal_root (u : ℝ) (hu : 0 < u) (X : ℂ)
    (hX : X = (u : ℂ) + 6 + 25 / (u : ℂ)) (h : Newton.phi X X = 0) :
    X = 36 ∧ 1 / X = 1 / 36 := by
  have hbound : 16 ≤ u + 6 + 25/u := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hu]
    nlinarith [sq_nonneg (u - 5)]
  have hre : 16 ≤ X.re := by
    rw [hX]
    have he : (u : ℂ) + 6 + 25 / (u : ℂ) = ((u + 6 + 25/u : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [he, Complex.ofReal_re]
    exact hbound
  have hf : -(X + 9) * (X + 4)^2 * (X - 1) * (X - 4) * (X - 36) = 0 := by
    rw [← h]
    unfold Newton.phi
    ring
  have hx : X = 36 := by
    simp only [mul_eq_zero, neg_eq_zero, pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0),
      sub_eq_zero, add_eq_zero_iff_eq_neg] at hf
    rcases hf with (((h9 | h4) | h1) | h4') | h36
    · rw [h9] at hre
      norm_num at hre
    · rw [h4] at hre
      norm_num at hre
    · rw [h1] at hre
      norm_num at hre
    · rw [h4'] at hre
      norm_num at hre
    · exact h36
  exact ⟨hx, by rw [hx]⟩

theorem cm_from_product (X : ℂ → ℂ) (τ : ℂ)
    (hfr : τ/3 = -1/(10*τ)) (hinv : X (-1/(10*τ)) = X τ)
    (u : ℝ) (hu : 0 < u) (hX : X τ = (u : ℂ) + 6 + 25 / (u : ℂ))
    (prod : ∀ y : ℂ, (y-X (3*τ))*(y-X (τ/3))*(y-X ((τ+1)/3))*(y-X ((τ+2)/3)) =
      Newton.phi (X τ) y) :
    X τ = 36 ∧ 1 / X τ = 1 / 36 := by
  apply diagonal_root u hu _ hX
  rw [← prod, hfr, hinv, sub_self, mul_zero, zero_mul, zero_mul]

end Q494.Eta
