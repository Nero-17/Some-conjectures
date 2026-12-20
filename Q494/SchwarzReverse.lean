import Mathlib

namespace Q494
open Polynomial

theorem schwarz_reverse {L : Type*} [Field L] (j : ℂ →+* L)
    (Q : Polynomial ℂ) (hdeg : Q.natDegree ≤ 4) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 4 ∧
      ∀ t : L, t ≠ 0 → P.eval₂ j t = t^4 * Q.eval₂ j t⁻¹ := by
  have hexp : Q = C (Q.coeff 4) * X^4 + C (Q.coeff 3) * X^3 +
      C (Q.coeff 2) * X^2 + C (Q.coeff 1) * X^1 + C (Q.coeff 0) * X^0 := by
    ext n
    simp only [coeff_add, coeff_C_mul_X_pow]
    by_cases hn : n ≤ 4
    · interval_cases n <;> simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < n)]
      split_ifs <;> first | omega | simp
  refine ⟨C (Q.coeff 0) * X^4 + C (Q.coeff 1) * X^3 + C (Q.coeff 2) * X^2 +
    C (Q.coeff 3) * X^1 + C (Q.coeff 4) * X^0, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [coeff_add, coeff_C_mul_X_pow]
    split_ifs <;> first | omega | simp
  · intro t ht
    conv_rhs => rw [hexp]
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    field_simp <;> ring

end Q494
