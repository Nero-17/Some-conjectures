import SquareTails
import BetaReal
import Mathlib.Analysis.Real.Pi.Bounds

open Real Set MeasureTheory Filter
namespace FujiiPaper

private theorem decay_integral (b : ℝ) :
    (∫ t : ℝ in Ioi b, exp (-t/45)) = 45*exp (-b/45) := by
  have h := integral_exp_mul_Ioi (by norm_num : -(1/45:ℝ)<0) b
  simpa only [show ∀ t : ℝ, -(1/45:ℝ)*t = -t/45 by intro t; ring] using h.trans
    (show -exp (-(1/45:ℝ)*b)/(-(1/45)) = 45*exp (-(1/45:ℝ)*b) by ring)

private theorem decay_integrable (b : ℝ) : IntegrableOn (fun t : ℝ => exp (-t/45)) (Ioi b) := by
  apply Integrable.of_integral_ne_zero
  rw [decay_integral]; positivity

private theorem reciprocal_contour_integrable :
    IntegrableOn (fun t : ℝ => exp (-t/45)/max (1/2) t) (Ioi 0) := by
  have hd (t : ℝ) : 0 < max (1/2:ℝ) t := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  apply ((decay_integrable 0).const_mul 2).mono' (by
      exact ((show Continuous (fun t : ℝ => exp (-t/45)) by fun_prop).div
        (continuous_const.max continuous_id) (fun t => (hd t).ne')).aestronglyMeasurable)
  filter_upwards with t
  rw [Real.norm_of_nonneg (div_nonneg (exp_pos _).le (hd _).le)]
  apply (div_le_iff₀ (hd t)).mpr
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (1/2:ℝ) t) (exp_pos (-t/45)).le]

private theorem reciprocal_contour_integral :
    (∫ t : ℝ in Ioi 0, exp (-t/45)/max (1/2) t) < 7 := by
  let f := fun t : ℝ => exp (-t/45)/max (1/2) t
  have hi : IntegrableOn f (Ioi 0) := reciprocal_contour_integrable
  have cut := integral_split_positive_tail (by norm_num : (0:ℝ)≤1/2) hi
  have cut' := integral_split_positive_tail (by norm_num : (1/2:ℝ)≤45)
    (hi.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1/2)))
  have small : (∫ t in Ioc 0 (1/2), f t) ≤ 1 := calc
    _ ≤ ∫ _ : ℝ in Ioc 0 (1/2:ℝ), (2:ℝ) := by
      apply integral_mono_ae (hi.mono_set Ioc_subset_Ioi_self) (integrableOn_const measure_Ioc_lt_top.ne)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      dsimp only [f]; rw [max_eq_left ht.2]
      have := exp_le_one_iff.mpr (show -t/45 ≤ 0 by linarith [ht.1]); linarith
    _ = _ := by rw [setIntegral_const,Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
  have mid : (∫ t in Ioc (1/2) 45, f t) ≤ log (45/(1/2)) := calc
    _ ≤ ∫ t : ℝ in Ioc (1/2) 45, 1/t := by
      have hcont : ContinuousOn (fun t : ℝ => 1/t) (Icc (1/2) 45) :=
        continuousOn_const.div continuousOn_id (fun x hx => by dsimp; linarith [hx.1])
      apply integral_mono_ae (hi.mono_set (fun x hx => show 0 < x by linarith [hx.1]))
        (IntegrableOn.mono_set hcont.integrableOn_Icc Ioc_subset_Icc_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      dsimp only [f]; rw [max_eq_right ht.1.le]
      exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by linarith [ht.1])) (by linarith [ht.1])
    _ = _ := by rw [← intervalIntegral.integral_of_le (by norm_num),integral_one_div_of_pos (by norm_num) (by norm_num)]
  have tail : (∫ t in Ioi 45, f t) ≤ 1 := calc
    _ ≤ ∫ t : ℝ in Ioi 45, exp (-t/45)*(1/45) := by
      apply integral_mono_ae (hi.mono_set (Ioi_subset_Ioi (by norm_num))) ((decay_integrable 45).mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [f]; rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact one_div_le_one_div_of_le (by norm_num) (ht.le.trans (le_max_right ..))
    _ ≤ _ := by rw [integral_mul_const,decay_integral]; linarith [exp_le_one_iff.mpr (by norm_num : -(45:ℝ)/45 ≤ 0)]
  have hl : log (45/(1/2):ℝ) < 5 := by
    apply (log_lt_iff_lt_exp (by norm_num)).mpr
    have h := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : (5:ℕ) ≠ 0)
    rw [← exp_nat_mul] at h; norm_num at h ⊢; linarith
  change (∫ t in Ioi 0, f t) < 7
  linarith only [small,mid,tail,hl,cut,cut']

/-- Scalar majorant for the effective contour on the line shifted to
real part minus one half, after symmetry about the real axis. -/
noncomputable def effectiveContourWeight (t : ℝ) : ℝ := exp (-t/45)*(10+t)/max (1/2) t

private theorem weight_le {t : ℝ} (ht : 0 ≤ t) :
    effectiveContourWeight t ≤ 21*exp (-t/45) := by
  have hd : 0 < max (1/2:ℝ) t := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  unfold effectiveContourWeight
  apply (div_le_iff₀ hd).mpr
  have h : 10+t ≤ 21*max (1/2:ℝ) t := by linarith [le_max_left (1/2:ℝ) t,le_max_right (1/2:ℝ) t]
  nlinarith [mul_le_mul_of_nonneg_left h (exp_pos (-t/45)).le]

private theorem weight_nn {t : ℝ} (ht : 0≤t) : 0 ≤ effectiveContourWeight t := by
  dsimp [effectiveContourWeight]; positivity

private theorem abs_weight_integrable : Integrable (fun t : ℝ => effectiveContourWeight |t|) := by
  have hi : Integrable (fun t : ℝ => exp (-|t|/45)) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_comp_abs (f := fun t : ℝ => exp (-t/45)),decay_integral]; norm_num
  apply (hi.const_mul 21).mono' _ (Eventually.of_forall (fun t => ?_))
  · exact ((show Continuous (fun t : ℝ => exp (-|t|/45)*(10+|t|)) by fun_prop).div
      (continuous_const.max continuous_abs) (fun t => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ |t|)).ne')).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (weight_nn (abs_nonneg _))]; exact weight_le (abs_nonneg t)

theorem effective_contour_integral :
    2.5/π*(∫ t : ℝ in Ioi 0, effectiveContourWeight t) < 100 := by
  have hi : IntegrableOn effectiveContourWeight (Ioi 0) := by
    apply abs_weight_integrable.integrableOn.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using congrArg effectiveContourWeight (abs_of_pos ht)
  let f := fun t : ℝ => exp (-t/45)/max (1/2) t
  have hf : IntegrableOn f (Ioi 0) := reciprocal_contour_integrable
  have h := integral_mono_ae hi ((decay_integrable 0).add (hf.const_mul 10)) (by
    filter_upwards with t
    dsimp only [Pi.add_apply,f,effectiveContourWeight]
    have hd : 0 < max (1/2:ℝ) t := lt_of_lt_of_le (by norm_num) (le_max_left ..)
    field_simp
    linarith [le_max_right (1/2:ℝ) t])
  simp only [Pi.add_apply] at h
  rw [integral_add (decay_integrable 0) (hf.const_mul 10),integral_const_mul,decay_integral] at h
  norm_num at h
  have hr : (∫ t in Ioi 0, f t) < 7 := reciprocal_contour_integral
  rw [div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_three]

/-- Any complex contour integrand satisfying the explicit pointwise bound
has normalized integral of norm strictly less than 100 times its scale. -/
theorem effective_contour_norm {F : ℝ → ℂ} {scale : ℝ} (hs : 0 < scale)
    (hF : ∀ t, ‖F t‖ ≤ (2.5*scale)*effectiveContourWeight |t|) :
    ‖∫ t, F t‖/(2*π) < 100*scale := by
  have h := (norm_integral_le_integral_norm F).trans
    (integral_mono_of_nonneg (Eventually.of_forall (fun t => norm_nonneg (F t)))
      (abs_weight_integrable.const_mul (2.5*scale)) (Eventually.of_forall hF))
  rw [integral_const_mul,integral_comp_abs] at h
  have hbase := effective_contour_integral
  rw [div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos] at hbase
  apply (div_lt_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mpr
  nlinarith [mul_lt_mul_of_pos_right hbase hs]

/-- The left vertical integral in the first-order Mellin shift with its
Gamma and logarithmic-derivative inputs exposed separately. -/
theorem effective_shifted_vertical {a u y : ℝ} (hu : 0 ≤ u)
    (hGamma : ∀ t : ℝ, ‖Complex.Gamma (1+(⟨-u-1/2,t⟩:ℂ)/a)‖ ≤ 2.5*exp (-|t|/45))
    (hBeta : ∀ t : ℝ, ‖logDeriv dirichletBeta (⟨-1/2,t⟩:ℂ)‖ ≤ 10+|t|) :
    ‖∫ t : ℝ, Complex.exp ((⟨-u-1/2,t⟩:ℂ)*y) *
      (Complex.Gamma (1+(⟨-u-1/2,t⟩:ℂ)/a)/(⟨-u-1/2,t⟩:ℂ)) *
      (-logDeriv dirichletBeta (⟨-1/2,t⟩:ℂ))‖/(2*π) < 100*exp ((-u-1/2)*y) := by
  apply effective_contour_norm (exp_pos _)
  intro t
  let z : ℂ := ⟨-u-1/2,t⟩
  have hz : max (1/2:ℝ) |t| ≤ ‖z‖ := by
    apply max_le _ (Complex.abs_im_le_norm z)
    apply le_trans _ (Complex.abs_re_le_norm z)
    change _ ≤ |-u-1/2|
    rw [abs_of_nonpos (by linarith)]; linarith
  have hp : 0 < max (1/2:ℝ) |t| := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  change ‖Complex.exp (z*y)*(Complex.Gamma (1+z/a)/z)*(-logDeriv dirichletBeta _)‖ ≤ _
  rw [norm_mul,norm_mul,norm_div,norm_neg,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  dsimp only [z,Complex.re]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
    (hGamma t) hp hz) (exp_pos _).le) (hBeta t) (norm_nonneg _) (by positivity)).trans_eq
    (by unfold effectiveContourWeight; ring)

/-- Integrating the vertical-line remainder over the shift parameter
produces the extra factor (1/y) in the effective explicit formula. -/
theorem integrated_vertical_remainder {F : ℝ → ℂ} {y : ℝ} (hy : 0 < y)
    (hF : ∀ u ∈ Ioc (0:ℝ) 2, ‖F u‖ ≤ 100*exp ((-u-1/2)*y)) :
    ‖∫ u in Ioc (0:ℝ) 2, F u‖ ≤ 100*exp (-y/2)/y := by
  let C := 100*exp (-y/2)
  have he : (∫ u : ℝ in Ioi 0, exp (-y*u)) = 1/y := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hy)]; simp
  have hi : IntegrableOn (fun u : ℝ => exp (-y*u)) (Ioi 0) :=
    Integrable.of_integral_ne_zero (he.trans_ne (by positivity))
  have hc : IntegrableOn (fun u : ℝ => C*exp (-y*u)) (Ioi 0) := hi.const_mul _
  have h := (norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0:ℝ) 2)) F).trans
    (integral_mono_of_nonneg (Eventually.of_forall (fun u => norm_nonneg (F u)))
      (hc.mono_set Ioc_subset_Ioi_self) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact (hF u hu).trans_eq (by dsimp [C]; rw [mul_assoc,← exp_add]; congr 2; ring)))
  apply h.trans
  calc
    _ ≤ ∫ u : ℝ in Ioi 0, C*exp (-y*u) := setIntegral_mono_set hc
      (Eventually.of_forall (fun u => by dsimp [C]; positivity)) (Eventually.of_forall Ioc_subset_Ioi_self)
    _ = _ := by rw [integral_const_mul,he]; dsimp [C]; ring

end FujiiPaper
