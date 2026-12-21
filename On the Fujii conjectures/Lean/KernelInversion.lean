import KernelBranch
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Complex Set MeasureTheory
namespace FujiiPaper

theorem kernel_vertical_integrable (kernel : MellinFamily) {a r σ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ) :
    VerticalIntegrable (mellin (fun t => (kernel.K a r t : ℂ))) σ := by
  let M := mellin (fun t => (kernel.K a r t : ℂ))
  obtain ⟨F,hF,_,he⟩ := kernel_mellin_analytic kernel ha hr
  have hre (v : ℝ) : ((σ:ℂ)+v*I).re = σ := by simp [Complex.mul_re]
  have him (v : ℝ) : ((σ:ℂ)+v*I).im = v := by simp [Complex.mul_im]
  have hc : Continuous (fun v : ℝ => F ((σ:ℂ)+v*I)) := continuous_iff_continuousAt.mpr fun v =>
    (hF _ (by change 0 < ((σ:ℂ)+v*I).re; rwa [hre])).continuousAt.comp
      (f := fun w : ℝ => (σ:ℂ)+w*I) (by fun_prop)
  obtain ⟨D,hD,hd⟩ := mellin_rapid_decay_box 2 hσ le_rfl ha le_rfl (r₁ := r) hr
  let E := (Real.Gamma (σ/a)/a)^r
  have hE : 0 < E := Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (div_pos hσ ha)) ha) _
  change Integrable (fun v : ℝ => M ((σ:ℂ)+v*I))
  have hEq (v : ℝ) := he ((σ:ℂ)+v*I) (by rwa [hre])
  apply (integrable_inv_one_add_sq.const_mul (2*max D E)).mono'
  · exact hc.aestronglyMeasurable.congr (Filter.Eventually.of_forall hEq)
  · apply Filter.Eventually.of_forall
    intro v
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have hlow := kernel_mellin_norm_bound kernel ha hr (z := (σ:ℂ)+v*I) (by rwa [hre])
    rw [hre] at hlow
    change ‖M _‖ ≤ E at hlow
    by_cases hv : 1 ≤ |v|
    · obtain ⟨w,hw,hm⟩ := kernel_branch_at kernel ha (z := (σ:ℂ)+v*I) (by rwa [hre])
      have h := hd ((σ:ℂ)+v*I) a r w (hre v).ge (hre v).le le_rfl le_rfl le_rfl le_rfl
        (by rwa [him]) hw
      rw [← hm r hr,him,sq_abs] at h
      change v^2*‖M _‖ ≤ D at h
      nlinarith only [h,hlow,le_max_left D E,le_max_right D E]
    · have hv' : v^2 ≤ 1 := by
        rw [← sq_abs]; exact ((sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (le_of_not_ge hv)).trans (by norm_num)
      calc
        _ ≤ ‖M ((σ:ℂ)+v*I)‖ * 2 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ ≤ 2*max D E := by linarith only [hlow,le_max_right D E]

/-- Pointwise inversion of the actual kernel on every positive line. -/
theorem kernel_pointwise_inversion (kernel : MellinFamily) {a r σ x : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ) (hx : 0 < x) :
    mellinInv σ (mellin (fun t => (kernel.K a r t : ℂ))) x = (kernel.K a r x : ℂ) := by
  have hc : ContinuousOn (fun t => (kernel.K a r t : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (kernel.continuousOn _ _ ha hr)
  apply mellin_inversion _ _ hx _ (kernel_vertical_integrable kernel ha hr hσ)
    (hc.continuousAt (isOpen_Ioi.mem_nhds hx))
  apply (mellin_convergent_iff_norm (Subset.rfl) measurableSet_Ioi
    (hc.aestronglyMeasurable measurableSet_Ioi)).mpr
  apply (kernel.moments a r σ ha hr hσ).1.congr_fun _ measurableSet_Ioi
  intro t ht
  simp [Complex.norm_real,Real.norm_of_nonneg (kernel.positive a r t ha hr ht).le,mul_comm]

/-- The normalization used on the initial contour: dilation of the density
by n contributes n to the power -s. -/
theorem kernel_scaled_inversion (kernel : MellinFamily) {a r σ n : ℝ} (y : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ) (hn : 0 < n) :
    (kernel.K a r (n*Real.exp (-y)) : ℂ) =
      (1/(2*Real.pi) : ℝ) • ∫ v : ℝ,
        (n:ℂ)^(-((σ:ℂ)+v*I)) * mellin (fun t => (kernel.K a r t : ℂ)) ((σ:ℂ)+v*I) *
          Complex.exp (((σ:ℂ)+v*I)*y) := by
  rw [← kernel_pointwise_inversion kernel ha hr hσ (mul_pos hn (Real.exp_pos _)),mellinInv]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  dsimp only
  rw [smul_eq_mul,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hn.le (Real.exp_pos _).le]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos (-y)).ne' : (Real.exp (-y):ℂ) ≠ 0),
    ← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
  push_cast
  ring_nf

end FujiiPaper
