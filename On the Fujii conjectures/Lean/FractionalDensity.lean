import FractionalLimit

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace FujiiPaper
noncomputable section

/-- Consecutive Gamma moments force mass above every logarithmic threshold. -/
theorem log_gamma_moments_tail_pos {r : ℝ} (hr : 0 < r) {μ : Measure ℝ}
    (hm : ∀ s : ℝ, 0 < s → Integrable (fun x => exp ((s-1)*x)) μ ∧
      (∫ x, exp ((s-1)*x) ∂μ) = Gamma s ^ r) (R : ℝ) : 0 < μ (Ioi R) := by
  by_contra! h
  have hx : ∀ᵐ x ∂μ, x ≤ R := by
    apply ae_iff.mpr
    simpa only [not_le] using le_antisymm h bot_le
  let s := exp ((R+1)/r)
  have hs : 0 < s := exp_pos _
  have hpoint : ∀ᵐ x ∂μ, exp ((s+1-1)*x) ≤ exp R * exp ((s-1)*x) := by
    filter_upwards [hx] with x hx
    rw [← exp_add, exp_le_exp]
    linarith
  have hle := integral_mono_ae (hm _ (by linarith : 0 < s+1)).1
    ((hm s hs).1.const_mul (exp R)) hpoint
  rw [(hm _ (by linarith : 0 < s+1)).2, integral_const_mul, (hm _ hs).2,
    Gamma_add_one hs.ne', mul_rpow hs.le (Gamma_pos_of_pos hs).le] at hle
  have bad := (mul_le_mul_iff_left₀ (rpow_pos_of_pos (Gamma_pos_of_pos hs) r)).mp hle
  dsimp [s] at bad
  rw [← exp_mul, div_mul_cancel₀ _ hr.ne', exp_le_exp] at bad
  linarith

/-- Convolution of a tilted logarithmic law with a bounded continuous one-sided
kernel gives a continuous density, positive everywhere if the law has no upper endpoint. -/
theorem tilted_log_convolution_regular {μ : Measure ℝ} {k : ℝ}
    (hi : Integrable (fun y => exp (k*y)) μ) (ht : ∀ x : ℝ, 0 < μ (Ioi x))
    {h : ℝ → ℝ} (hc : Continuous h) (hn : ∀ z, 0 ≤ h z)
    (hp : ∀ z > 0, 0 < h z) {B : ℝ} (hb : ∀ z, h z ≤ B) :
    Continuous (fun x => ∫ y, exp (k*y) * h (y-x) ∂μ) ∧
      ∀ x, 0 < ∫ y, exp (k*y) * h (y-x) ∂μ := by
  have m (x : ℝ) : AEStronglyMeasurable (fun y => exp (k*y) * h (y-x)) μ := by
    fun_prop
  have bound (x y : ℝ) : ‖exp (k*y) * h (y-x)‖ ≤ exp (k*y) * B := by
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hn _))]
    exact mul_le_mul_of_nonneg_left (hb _) (exp_pos _).le
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun y => exp (k*y)*B)
    · exact Eventually.of_forall m
    · exact Eventually.of_forall fun z => ae_of_all _ (bound z)
    · exact hi.mul_const _
    · exact ae_of_all _ fun y => (show Continuous (fun z => exp (k*y)*h (y-z)) by fun_prop).continuousAt
  · intro x
    have hint := (hi.mul_const B).mono' (m x) (ae_of_all _ (bound x))
    apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y =>
      mul_nonneg (exp_pos _).le (hn (y-x))) hint).mpr
    apply (ht x).trans_le (measure_mono ?_)
    exact fun y hy => (mul_pos (exp_pos _) (hp _ (sub_pos.mpr hy))).ne'

/-- A bounded smoothing kernel with the finite Gamma-ratio transform suffices
to construct the pointwise density required by the paper. -/
theorem hasGammaMoments_of_ratio_kernel {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hc : Continuous h) (hn : ∀ z, 0 ≤ h z)
    (hp : ∀ z > 0, 0 < h z) {B : ℝ} (hb : ∀ z, h z ≤ B)
    (hm : ∀ s > 0, (∫ z, h z * exp (-((s-1)*z))) = Gamma s ^ r / Gamma (s+k)^r) :
    ∃ f : ℝ → ℝ, HasGammaMoments r f := by
  obtain ⟨μ, φ, hφ, hμ⟩ := fractionalLogLaw_exists_limit hr
  have law (s : ℝ) (hs : 0 < s) := fractionalLogLaw_limit_moments hr hφ hμ hs
  let D := fun x : ℝ => ∫ y, exp (k*y)*h (y-x) ∂(μ : Measure ℝ)
  have hreg := tilted_log_convolution_regular (μ := (μ : Measure ℝ)) (k := k)
    (by simpa using (law (k+1) (by linarith)).1) (log_gamma_moments_tail_pos hr law) hc hn hp hb
  refine ⟨fun t => D (log t)/t, fun t ht => div_pos (hreg.2 _) ht,
    (hreg.1.comp_continuousOn (continuousOn_log.mono (fun _ ht => (ne_of_gt ht)))).div
      continuousOn_id (fun _ ht => ne_of_gt ht), ?_⟩
  intro s hs
  let T := Gamma s ^ r / Gamma (s+k)^r
  have hsk : 0 < s+k := by linarith
  have hT : 0 < T := div_pos (rpow_pos_of_pos (Gamma_pos_of_pos hs) _)
    (rpow_pos_of_pos (Gamma_pos_of_pos hsk) _)
  let H := fun y x : ℝ => exp (k*y)*h (y-x)*exp ((s-1)*x)
  have inner (y : ℝ) : (∫ x, H y x) = exp ((s+k-1)*y)*T := by
    rw [show T = ∫ z, h z * exp (-((s-1)*z)) from (hm s hs).symm, ← integral_const_mul]
    rw [← integral_sub_left_eq_self (fun z => exp ((s+k-1)*y)*(h z * exp (-((s-1)*z)))) volume y]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only [H]
      rw [show (s+k-1)*y = k*y + (s-1)*y by ring, exp_add,
        show -((s-1)*(y-x)) = (s-1)*x - (s-1)*y by ring, exp_sub]
      field_simp
  have hprod : Integrable (fun p : ℝ × ℝ => H p.1 p.2) ((μ : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff (by dsimp [H]; fun_prop)).mpr
    constructor
    · exact ae_of_all _ fun y => Integrable.of_integral_ne_zero ((inner y).trans_ne (mul_pos (exp_pos _) hT).ne')
    · apply ((law _ hsk).1.mul_const T).congr
      exact ae_of_all _ fun y => by
        change _ = ∫ x, ‖H y x‖
        have en (x : ℝ) : ‖H y x‖ = H y x := Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg (exp_pos _).le (hn _)) (exp_pos _).le)
        simp_rw [en, inner]
  have logmoment : (∫ x, D x * exp ((s-1)*x)) = Gamma s ^ r := by
    calc
      _ = ∫ x, ∫ y, H y x ∂(μ : Measure ℝ) := by simp only [D,H,integral_mul_const]
      _ = ∫ y, ∫ x, H y x ∂volume ∂(μ : Measure ℝ) := (integral_integral_swap hprod).symm
      _ = Gamma s ^ r := by
        simp_rw [inner]
        rw [integral_mul_const, (law _ hsk).2]
        dsimp [T]
        field_simp
  have subst := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t : ℝ => D (log t)/t*t^(s-1))
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at subst
  rw [subst, ← logmoment]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [abs_of_pos (exp_pos _), smul_eq_mul, log_exp, ← exp_mul, mul_comm x]
    field_simp

end
end FujiiPaper
