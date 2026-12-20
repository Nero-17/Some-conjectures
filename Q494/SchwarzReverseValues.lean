import Q494.SchwarzReverse

namespace Q494
open Polynomial

theorem schwarz_reverse_values {L : Type*} [Field L] (j : ℂ →+* L)
    (Q : Polynomial ℂ) (hdeg : Q.natDegree ≤ 4)
    (h0 : Q.eval 0 = 1920)
    (hp : Q.eval 16 = 16^2*(2*16-12)^2*(3/8))
    (hm : Q.eval (-4) = (-4)^2*(2*(-4)-12)^2*(3/8)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 4 ∧ P.coeff 4 = (15/32)*64^2 ∧
      P.eval (1/16) = (3/8)*((1/16)*(-12-128*(1/16)))^2 ∧
      P.eval (-1/4) = (3/8)*((-1/4)*(-12-128*(-1/4)))^2 ∧
      ∀ t : L, t ≠ 0 → P.eval₂ j t = t^4 * Q.eval₂ j t⁻¹ := by
  have hexp : Q = C (Q.coeff 4) * X^4 + C (Q.coeff 3) * X^3 +
      C (Q.coeff 2) * X^2 + C (Q.coeff 1) * X^1 + C (Q.coeff 0) * X^0 := by
    ext n
    simp only [coeff_add, coeff_C_mul_X_pow]
    by_cases hn : n ≤ 4
    · interval_cases n <;> simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < n)]
      split_ifs <;> first | omega | simp
  conv at hp => lhs; rw [hexp]
  conv at hm => lhs; rw [hexp]
  conv at h0 => lhs; rw [hexp]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hp hm h0
  refine ⟨C (Q.coeff 0) * X^4 + C (Q.coeff 1) * X^3 + C (Q.coeff 2) * X^2 +
    C (Q.coeff 3) * X^1 + C (Q.coeff 4) * X^0, ?_, ?_, ?_, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [coeff_add, coeff_C_mul_X_pow]
    split_ifs <;> first | omega | simp
  · simp only [coeff_add, coeff_C_mul_X_pow]
    norm_num at h0 ⊢
    exact h0
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination (1/65536 : ℂ) * hp
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination (1/256 : ℂ) * hm
  · intro t ht
    conv_rhs => rw [hexp]
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    field_simp <;> ring

end Q494
