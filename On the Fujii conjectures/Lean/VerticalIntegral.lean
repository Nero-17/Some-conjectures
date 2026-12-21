import TruncatedShift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Complex Filter MeasureTheory
namespace FujiiPaper

theorem beta_uniform_vertical_majorant (hRH : BetaCriticalLine) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1/4 ≤ x → d ≤ |x-1/2| →
      ‖logDeriv dirichletBeta (⟨x,t⟩ : ℂ)‖ ≤ C*(2+|t|) := by
  obtain ⟨A,B,K,hA,hB,hK,hh⟩ := beta_strip_separated
  obtain ⟨C,hC,hR⟩ := beta_right_bounds
  refine ⟨max ((A+B/d)*K) C,lt_of_lt_of_le hC (le_max_right ..),?_⟩
  intro x t hx hgap
  by_cases hx' : x ≤ 2
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith [abs_nonneg t]))
    have h := hh (⟨x,t⟩ : ℂ) d hx hx' hd (fun z hp he => by
      have hr := beta_positive_zero_re hRH hp he
      exact hgap.trans (by simpa [Complex.sub_re,hr] using Complex.abs_re_le_norm ((⟨x,t⟩ : ℂ)-z)))
    apply h.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Real.log_le_sub_one_of_pos (mul_pos (by linarith) (by linarith [abs_nonneg t]))).trans
      (sub_le_self _ zero_le_one)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith [abs_nonneg t]))
    have h := (hR (⟨x,t⟩ : ℂ) (by change 2 ≤ x; linarith)).2
    rw [neg_div,norm_neg] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by change 2-x ≤ 0; linarith)).trans
      (by linarith [abs_nonneg t])

theorem beta_vertical_majorant (hRH : BetaCriticalLine) {x : ℝ} (hx : 1/4 ≤ x) (hgap : x ≠ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖logDeriv dirichletBeta (⟨x,t⟩ : ℂ)‖ ≤ C*(2+|t|) := by
  obtain ⟨C,hC,h⟩ := beta_uniform_vertical_majorant hRH (abs_pos.mpr (sub_ne_zero.mpr hgap))
  exact ⟨C,hC,fun t => h x t hx le_rfl⟩

theorem kernel_vertical_weight_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ x : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) (hx : 0 < x) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ t : ℝ,
      (1+t^2)*(2+|t|)*‖mellin (fun v => (kernel.K a r v : ℂ)) (⟨x,t⟩ : ℂ)‖ ≤ K := by
  obtain ⟨D,hD,hm⟩ := mellin_rapid_decay_box 3 hx le_rfl ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨L,hL,hg⟩ := scaled_gamma_strip 0 hx le_rfl ha₀ haa
  let E := (max L 1)^r₁
  have hE : 0 < E := Real.rpow_pos_of_pos (lt_of_lt_of_le hL (le_max_left ..)) _
  refine ⟨6*max E D,by positivity,?_⟩
  intro a hₐ r hᵣ t
  have ha := ha₀.trans_le hₐ.1
  have hr := hr₀.trans_le hᵣ.1
  let M := fun t : ℝ => mellin (fun v => (kernel.K a r v : ℂ)) (⟨x,t⟩ : ℂ)
  have ht := abs_nonneg t
  by_cases h : 1 ≤ |t|
  · obtain ⟨w,he,hw⟩ := kernel_branch_at kernel ha (z := (⟨x,t⟩ : ℂ)) hx
    have hb := hm (⟨x,t⟩ : ℂ) a r w le_rfl le_rfl hₐ.1 hₐ.2 hᵣ.1 hᵣ.2 h he
    rw [← hw r hr] at hb
    change |t|^3*‖M t‖ ≤ D at hb
    have hs : 1 ≤ |t|^2 := by nlinarith [sq_nonneg (|t|-1)]
    have h1 : 1+t^2 ≤ 2*|t|^2 := by rw [sq_abs] at hs ⊢; linarith
    have h2 : 2+|t| ≤ 3*|t| := by linarith
    calc
      _ ≤ (2*|t|^2)*(3*|t|)*‖M t‖ := by gcongr
      _ = 6*(|t|^3*‖M t‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb.trans (le_max_right ..)) (by norm_num)
  · have hs : t^2 ≤ 1 := by
      rw [← sq_abs]; exact (sq_le_sq₀ ht zero_le_one).mpr (le_of_not_ge h) |>.trans (by norm_num)
    obtain ⟨w,hw,hv⟩ := kernel_branch_at kernel ha (z := (⟨x,t⟩ : ℂ)) hx
    have hb := hg (⟨x,t⟩ : ℂ) a le_rfl le_rfl hₐ.1 hₐ.2
    simp only [pow_zero,one_mul] at hb
    have he : ‖M t‖ ≤ E := by
      rw [show M t = _ from hv r hr,mellin_lift_norm r w,hw]
      exact (Real.rpow_le_rpow (norm_nonneg _) (hb.trans (le_max_left ..)) hr.le).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_right ..) hᵣ.2)
    calc
      _ ≤ (2:ℝ)*3*‖M t‖ := by gcongr <;> linarith
      _ ≤ 6*max E D := by simpa only [show (2:ℝ)*3 = 6 by norm_num] using mul_le_mul_of_nonneg_left (he.trans (le_max_left E D)) (show (0:ℝ) ≤ 2*3 by norm_num)

theorem shiftedKernel_uniform_height_bound_box (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a₀ a₁ r₀ r₁ x d : ℝ} (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) (hx : 0 < x) (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ u y t : ℝ, 1/4 ≤ x+u → d ≤ |x+u-1/2| →
      ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖ ≤
        (A*Real.exp (x*y))*(1+t^2)⁻¹ := by
  obtain ⟨B,hB,hβ⟩ := beta_uniform_vertical_majorant hRH hd
  obtain ⟨K,hK,hw⟩ := kernel_vertical_weight_box kernel ha₀ haa (r₁ := r₁) hr₀ hx
  refine ⟨B*K,mul_pos hB hK,?_⟩
  intro a hₐ r hᵣ u y t hline hgap
  let M := fun t : ℝ => mellin (fun v => (kernel.K a r v : ℂ)) (⟨x,t⟩ : ℂ)
  have hxy : (x:ℂ)+t*I = (⟨x,t⟩ : ℂ) := (Complex.mk_eq_add_mul_I ..).symm
  have hshift : (⟨x,t⟩ : ℂ)+u = (⟨x+u,t⟩ : ℂ) := by apply Complex.ext <;> simp
  let C := B*K*Real.exp (x*y)
  change ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖ ≤ C*(1+t^2)⁻¹
  rw [hxy,shiftedKernelIntegrand,norm_mul,norm_neg,norm_mul,Complex.norm_exp,hshift]
  change ‖logDeriv dirichletBeta (⟨x+u,t⟩ : ℂ)‖ * ‖M t‖ * Real.exp _ ≤ C*(1+t^2)⁻¹
  rw [show ((⟨x,t⟩ : ℂ)*(y:ℂ)).re = x*y by simp [Complex.mul_re],← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (B*(2+|t|))*‖M t‖*Real.exp (x*y)*(1+t^2) := by gcongr; exact hβ (x+u) t hline hgap
    _ = B*((1+t^2)*(2+|t|)*‖M t‖)*Real.exp (x*y) := by ring
    _ ≤ C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw a hₐ r hᵣ t) hB.le) (Real.exp_pos _).le

theorem shiftedKernel_uniform_height_bound (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r x d : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ u y t : ℝ, 1/4 ≤ x+u → d ≤ |x+u-1/2| →
      ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖ ≤
        (A*Real.exp (x*y))*(1+t^2)⁻¹ := by
  obtain ⟨C,hC,h⟩ := shiftedKernel_uniform_height_bound_box kernel hRH ha le_rfl (r₁ := r) hr hx hd
  exact ⟨C,hC,h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩⟩

/-- Absolute convergence of the actual shifted integrand on any positive
vertical line used in the contour shift, on either side of the pole line. -/
theorem shiftedKernel_vertical_integrable (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r x u : ℝ} (y : ℝ) (ha : 0 < a) (hr : 0 < r) (hx : 0 < x)
    (hline : 1/4 ≤ x+u) (hgap : x+u ≠ 1/2) :
    Integrable (fun t : ℝ => shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)) := by
  let f := shiftedKernelIntegrand kernel a r u y
  have hxy (t : ℝ) : (x:ℂ)+t*I = (⟨x,t⟩ : ℂ) := (Complex.mk_eq_add_mul_I ..).symm
  have hshift (t : ℝ) : (⟨x,t⟩ : ℂ)+u = (⟨x+u,t⟩ : ℂ) := by apply Complex.ext <;> simp
  have hcont : Continuous (fun t : ℝ => f ((x:ℂ)+t*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hdiff := shiftedKernel_differentiableAt (u := u) (y := y) kernel ha hr
      (z := (⟨x,t⟩ : ℂ)) hx (fun he => hgap (beta_positive_zero_re hRH
        (by rw [hshift]; change 0 < x+u; linarith) he))
    apply ContinuousAt.comp (g := f) (f := fun v : ℝ => (x:ℂ)+v*I)
    · simpa only [hxy] using hdiff.continuousAt
    · fun_prop
  obtain ⟨A,hA,h⟩ := shiftedKernel_uniform_height_bound kernel hRH ha hr hx
    (abs_pos.mpr (sub_ne_zero.mpr hgap))
  exact (integrable_inv_one_add_sq.const_mul (A*Real.exp (x*y))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => h u y t hline le_rfl)

theorem shiftedKernel_vertical_limit (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r x u : ℝ} (y : ℝ) (ha : 0 < a) (hr : 0 < r) (hx : 0 < x)
    (hline : 1/4 ≤ x+u) (hgap : x+u ≠ 1/2) {H : ℕ → ℝ} (ht : Tendsto H atTop atTop) :
    let f := fun t : ℝ => shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)
    Tendsto (fun n => ∫ v in -H n..H n, f v) atTop (nhds (∫ v, f v)) :=
  intervalIntegral_tendsto_integral (shiftedKernel_vertical_integrable kernel hRH y ha hr hx hline hgap)
    (tendsto_neg_atTop_atBot.comp ht) ht

end FujiiPaper
