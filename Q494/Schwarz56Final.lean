import Q494.Schwarz56Limit
import Q494.Schwarz56Scaled

namespace Q494
open UpperHalfPlane Modular Eta Filter Function.Periodic
open scoped Topology

theorem schwarz56_final {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 4 ∧ P.coeff 4 = (15/32)*64^2 ∧
      P.eval (1/16) = (3/8)*((1/16)*(-12-128*(1/16)))^2 ∧
      P.eval (-1/4) = (3/8)*((-1/4)*(-12-128*(-1/4)))^2 ∧
      ∀ z : ℍ, actualX (z : ℂ) ≠ 0 →
        schwarzActual actualX (z : ℂ) =
          actualX (z : ℂ)^4 * P.eval ((actualX (z : ℂ))⁻¹) := by
  obtain ⟨hi,hj,hk⟩ := schwarz56_scaled
  have hn : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  obtain ⟨C,hl⟩ := schwarz56_limit (fun z : ℍ => qParam 1 (z : ℂ))
    (fun z : ℍ => (z : ℂ)) actualX _ _ _ hn digit_principal_q
    (fun z => digit_principal_ne (z : ℂ))
    (Eta.XCert.sunX_limit (fun z : ℍ => (z : ℂ)) digit_principal_q) hi hj hk
  exact schwarz56_join h hl

end Q494
