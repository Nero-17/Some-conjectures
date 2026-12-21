import Q494.EtaPhiZero

namespace Q494.Eta
open Polynomial

theorem polynomial_horner4 (P : Polynomial ℂ) (hP : P.natDegree ≤ 4) :
    ∃ a b c d e : ℂ, ∀ x : ℂ, P.eval x = horner4 a b c d e x := by
  refine ⟨P.coeff 4, P.coeff 3, P.coeff 2, P.coeff 1, P.coeff 0, ?_⟩
  have he : P = C (P.coeff 4) * X^4 + C (P.coeff 3) * X^3 +
      C (P.coeff 2) * X^2 + C (P.coeff 1) * X^1 + C (P.coeff 0) * X^0 := by
    ext n
    simp only [coeff_add, coeff_C_mul_X_pow]
    by_cases hn : n ≤ 4
    · interval_cases n <;> simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n)]
      split_ifs <;> first | omega | simp
  intro x
  conv_lhs => rw [he]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, horner4]
  ring

theorem denominator_constant (Q : Polynomial ℂ) (hQ : ∀ x : ℂ, Q.eval x ≠ 0) :
    Q = C (Q.coeff 0) := by
  have hdeg : Q.natDegree = 0 := by
    by_contra h
    have hd : Q.degree ≠ 0 := by
      intro he
      exact h (by unfold Polynomial.natDegree; rw [he]; rfl)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root Q (by first | exact hd | exact h | omega)
    exact hQ x hx
  exact eq_C_of_natDegree_eq_zero hdeg

theorem quotient_polynomial (P Q : Polynomial ℂ) (hQ : ∀ x : ℂ, Q.eval x ≠ 0) :
    ∃ F : Polynomial ℂ, F.natDegree ≤ P.natDegree ∧
      ∀ x : ℂ, P.eval x / Q.eval x = F.eval x := by
  refine ⟨P * C ((Q.coeff 0)⁻¹), ?_, ?_⟩
  · exact natDegree_mul_le.trans (by simp)
  · intro x
    have he : Q.eval x = Q.coeff 0 := by
      conv_lhs => rw [denominator_constant Q hQ, eval_C]
    rw [he, eval_mul, eval_C, div_eq_mul_inv]

theorem quotient_horner4 (P Q : Polynomial ℂ) (hP : P.natDegree ≤ 4)
    (hQ : ∀ x : ℂ, Q.eval x ≠ 0) :
    ∃ a b c d e : ℂ, ∀ x : ℂ, P.eval x / Q.eval x = horner4 a b c d e x := by
  obtain ⟨F,hF,h⟩ := quotient_polynomial P Q hQ
  obtain ⟨a,b,c,d,e,h'⟩ := polynomial_horner4 F (hF.trans hP)
  exact ⟨a,b,c,d,e,fun x => (h x).trans (h' x)⟩

end Q494.Eta
