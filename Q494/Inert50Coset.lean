import Q494.InertLaws
import Q494.PhiThetaCM
import Q494.T1InertProduct
import Q494.EtaCMAxis

namespace Q494.Modular
open Q494.Eta

set_option maxHeartbeats 800000 in
theorem inertSunN_coset28 {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) {p : ℕ} (hp : Odd p)
    (htcm : sunT sunU (cmRadical/10) = (36:ℂ)⁻¹) :
    slashEven (p-1) (inertSunN p) (hecke 31 (some 28)) (cmRadical/10) /
      sunTheta sunU (cmRadical/10)^(p-1) =
    31^(p-1) / (1+cmRadical)^(2*(p-1)) *
      inertFranelValue (3*(p-1)/4+1) (36:ℂ)⁻¹ := by
  have hx : actualX (cmRadical/10) ≠ 0 := by
    intro he
    change 1 / actualX (cmRadical/10) = (36:ℂ)⁻¹ at htcm
    rw [he] at htcm
    norm_num at htcm
  have hz : 0 < (cmRadical/10).im := by
    rw [show cmRadical / 10 = Complex.I * ((Real.sqrt 30 / 10 : ℝ) : ℂ) by
      unfold cmRadical
      push_cast
      ring]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add]
    positivity
  have hw := (positive_action !![1,-3;0,31] (cmRadical/10)
    (by norm_num [Matrix.det_fin_two]) hz).2
  have law (M : IntMat) (hm : InW10 1 M) :=
    inertSunN_slash h hp (χ := 1) (Or.inl ⟨rfl,rfl⟩) hm _ hw
  have ht := law !![1,1;0,1] (by norm_num [InW10, Matrix.det_fin_two])
  have he (z : ℂ) : slashEven (p-1) (inertSunN p) !![1,1;0,1] z =
      inertSunN p (z+1) := by
    simp [slashEven, fracAct, rowValue, Matrix.det_fin_two]
  rw [he] at ht
  rw [inert_coset_28 _ _ _ ht, inert_fixed_factor _ _ _ _
    (inertFranelValue (3*(p-1)/4+1) (36:ℂ)⁻¹)
    (by rw [div_pow, cmRadical_sq]; norm_num) sunTheta_cm_ne_zero
    (by rw [inertSunN_eq p hx, htcm])
    (law !![1,0;10,1] (by norm_num [InW10, Matrix.det_fin_two])),
    show 10 * (cmRadical / 10) = cmRadical by ring]

end Q494.Modular
