import Q494.EtaCriterion
import Q494.EtaDifferential

namespace Q494.Eta

noncomputable section

theorem h_formula (η : ℂ → ℂ) (z : ℂ) :
    quotient η hRow z = η z ^ 3 * η (5*z) / (η (2*z) * η (10*z)^3) := by
  norm_num [quotient, hRow, zpow_neg, div_eq_mul_inv, mul_inv_rev]
  <;> ring_nf <;> simp only [inv_pow] <;> ac_rfl

theorem u_formula (η : ℂ → ℂ) (z : ℂ) :
    quotient η uRow z = (η z * η (2*z) / (η (5*z) * η (10*z))) ^ 2 := by
  norm_num [quotient, uRow, zpow_neg, div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow]
  <;> ring_nf <;> simp only [inv_pow] <;> ac_rfl

theorem local_parameter (η τ : ℂ → ℂ) (q : ℂ)
    (hη : ∀ z : ℂ, 0 < z.im → η z ≠ 0) (hz : 0 < (τ q).im)
    (hd : DifferentiableAt ℂ (quotient η uRow ∘ τ) q)
    (hx : quotient η uRow (τ q) + 6 + 25 / quotient η uRow (τ q) ≠ 0) :
    let u := quotient η uRow ∘ τ
    (1 - 16 * etaParameter (u q)) * (1 + 4 * etaParameter (u q)) =
        etaRoot (u q) ^ 2 ∧
    q * deriv (fun z => etaParameter (u z)) q / etaParameter (u q) =
        -(q * deriv u q / u q) * etaRoot (u q) := by
  have hu : (quotient η uRow ∘ τ) q ≠ 0 := quotient_ne_zero hη uRow _ hz
  exact ⟨etaRoot_sq hu hx, etaParameter_log_deriv hd.hasDerivAt hu hx⟩

end
end Q494.Eta
