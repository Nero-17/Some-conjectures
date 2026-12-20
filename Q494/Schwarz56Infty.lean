import Q494.Trace50Infty
import Q494.SchwarzReverse

namespace Q494
open Filter Topology Polynomial

theorem schwarz56_infty {L : Type*} [Field L] (j : ℂ →+* L)
    (f : ℂ → ℂ) (z : ℂ) (Q : Polynomial ℂ) (hdeg : Q.natDegree ≤ 4)
    (hf : AnalyticAt ℂ f z) (ho : analyticOrderAt f z = 4)
    (he : ∀ᶠ u in 𝓝[≠] z, schwarzActual f u = Q.eval (f u)) :
    ∃ P : Polynomial ℂ, P.natDegree = 4 ∧ P.leadingCoeff = 1920 ∧
      P.coeff 4 = (15/32)*64^2 ∧
      ∀ t : L, t ≠ 0 → P.eval₂ j t = t^4 * Q.eval₂ j t⁻¹ := by
  have h0 := trace50_infty_order f z Q hf ho he
  have hexp : Q = C (Q.coeff 4) * X^4 + C (Q.coeff 3) * X^3 +
      C (Q.coeff 2) * X^2 + C (Q.coeff 1) * X^1 + C (Q.coeff 0) * X^0 := by
    ext n
    simp only [coeff_add, coeff_C_mul_X_pow]
    by_cases hn : n ≤ 4
    · interval_cases n <;> simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < n)]
      split_ifs <;> first | omega | simp
  conv at h0 => lhs; rw [hexp]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h0
  norm_num at h0
  let R : Polynomial ℂ := C (Q.coeff 0) * X^4 + C (Q.coeff 1) * X^3 +
    C (Q.coeff 2) * X^2 + C (Q.coeff 3) * X^1 + C (Q.coeff 4) * X^0
  have hc : R.coeff 4 = 1920 := by
    simp only [R, coeff_add, coeff_C_mul_X_pow]
    norm_num
    exact h0
  have hd : R.natDegree = 4 := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      simp only [R, coeff_add, coeff_C_mul_X_pow]
      split_ifs <;> first | omega | simp
    · by_contra! h
      rw [coeff_eq_zero_of_natDegree_lt h] at hc
      norm_num at hc
  refine ⟨R, hd, ?_, ?_, ?_⟩
  · change R.coeff R.natDegree = 1920
    rw [hd, hc]
  · rw [hc]
    norm_num
  · intro t ht
    conv_rhs => rw [hexp]
    simp only [R, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    field_simp <;> ring

end Q494
