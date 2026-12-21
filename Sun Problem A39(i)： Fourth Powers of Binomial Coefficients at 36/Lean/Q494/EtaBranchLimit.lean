import Q494.EtaConstant
import Q494.EtaQBranches

namespace Q494.Eta
open Filter Topology UpperHalfPlane Function

theorem branchZ_punctured :
    Tendsto (fun τ : UpperHalfPlane => branchZ τ) atImInfty (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨branchZ_tendsto, Eventually.of_forall ?_⟩
  intro τ
  change branchZ τ ≠ 0
  exact Complex.exp_ne_zero _

theorem phiError_tendsto (scaledX : ℂ → ℂ)
    (hs : ∀ τ : ℂ, 0 < τ.im →
      scaledX (Periodic.qParam 1 τ) = Periodic.qParam 1 τ * actualX τ)
    (y : ℂ)
    (hl : Tendsto (fun z : ℂ =>
      (y-scaledX (z^9)/z^9)*(y-scaledX z/z)*
      (y-branchW^2*scaledX (branchW*z)/z)*(y-branchW^4*scaledX (branchW^2*z)/z) -
      Newton.phi (scaledX (z^3)/z^3) y) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (phiError y) atImInfty (𝓝 0) := by
  apply (hl.comp branchZ_punctured).congr'
  refine Eventually.of_forall fun τ => ?_
  have ht : 0 < (τ : ℂ).im := τ.im_pos
  have hd (t : ℂ) (h : 0 < t.im) : 0 < (t/3).im := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
    positivity
  have h3 := hs (3*(τ : ℂ)) (by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (by norm_num) ht)
  have h0 := hs ((τ : ℂ)/3) (hd _ ht)
  have h1 := hs (((τ : ℂ)+1)/3) (hd _ (by simpa using ht))
  have h2 := hs (((τ : ℂ)+2)/3) (hd _ (by simpa using ht))
  have hb := hs (τ : ℂ) ht
  rw [branchQ_inf] at h3
  rw [branchQ_one] at h1
  rw [branchQ_two] at h2
  rw [branchQ_base] at hb
  change scaledX (branchZ (τ : ℂ)) = branchZ (τ : ℂ) * actualX ((τ : ℂ)/3) at h0
  have hn : branchZ (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hw (a : ℂ) : branchW^2 * (branchW * branchZ (τ : ℂ) * a) / branchZ (τ : ℂ) = a := by
    apply (div_eq_iff hn).mpr
    linear_combination (branchZ (τ : ℂ) * a) * branchW_cube
  have hw' (a : ℂ) : branchW^4 * (branchW^2 * branchZ (τ : ℂ) * a) / branchZ (τ : ℂ) = a := by
    apply (div_eq_iff hn).mpr
    linear_combination ((branchW^3 + 1) * branchZ (τ : ℂ) * a) * branchW_cube
  simp only [Function.comp_apply, phiError]
  rw [h3, h0, h1, h2, hb, hw, hw', mul_div_cancel_left₀ _ (pow_ne_zero 9 hn),
    mul_div_cancel_left₀ _ hn, mul_div_cancel_left₀ _ (pow_ne_zero 3 hn)]

end Q494.Eta

