import HigherPowers

open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace FujiiPaper

theorem square_kernel_growth_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ d : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ v : ℝ, 0 < v →
      ‖(kernel.K a r (v^2):ℂ)‖ ≤ C*v^(-d) := by
  obtain ⟨C,hC,h⟩ := scaled_kernel_bound_box kernel ha₀ haa (r₁ := r₁) hr₀ (x := d/2) (by positivity)
  refine ⟨C,hC,fun a hₐ r hᵣ v hv => ?_⟩
  have h' := h a hₐ r hᵣ (v^2) 0 (by positivity)
  simpa only [neg_zero,Real.exp_zero,mul_one,mul_zero,← Real.rpow_natCast_mul hv.le,
    Nat.cast_ofNat,show 2 * -(d/2) = -d by ring] using h'

private theorem square_kernel_mellin (kernel : MellinFamily) (a r : ℝ) (s : ℂ) :
    mellin (fun t => (kernel.K a r (t^2):ℂ)) s =
      mellin (fun t => (kernel.K a r t:ℂ)) (s/2) / 2 := by
  have h := mellin_comp_rpow (fun t => (kernel.K a r t:ℂ)) s 2
  simpa [Real.rpow_two,Complex.real_smul,div_eq_mul_inv,mul_comm] using h

/-- The constant and linear logarithmic moments used for the two square terms. -/
theorem square_kernel_log_moments (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    let M := mellin (fun t => (kernel.K a r t:ℂ))
    (∫ v in Ioi (0:ℝ), (kernel.K a r (v^2):ℂ)) = M (1/2)/2 ∧
    (∫ v in Ioi (0:ℝ), (Real.log v : ℂ)*(kernel.K a r (v^2):ℂ)) = deriv M (1/2)/4 ∧
    IntegrableOn (fun v : ℝ => (kernel.K a r (v^2):ℂ)) (Ioi 0) ∧
    IntegrableOn (fun v : ℝ => (Real.log v:ℂ)*(kernel.K a r (v^2):ℂ)) (Ioi 0) := by
  intro M
  let f := fun v : ℝ => (kernel.K a r (v^2):ℂ)
  have hg (d : ℝ) (hd : 0 < d) : ∃ C : ℝ, ∀ v : ℝ, 0 < v → ‖f v‖ ≤ C*v^(-d) := by
    obtain ⟨C,_,h⟩ := square_kernel_growth_box kernel ha le_rfl (r₁ := r) hr hd
    exact ⟨C,h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩⟩
  obtain ⟨C,hC⟩ := hg 2 (by norm_num)
  obtain ⟨B,hB⟩ := hg (1/2) (by norm_num)
  have htop : f =O[atTop] (fun v : ℝ => v^(-(2:ℝ))) := by
    apply isBigO_iff.mpr
    refine ⟨C,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    simpa [Real.norm_eq_abs,abs_of_pos hv,abs_of_nonneg (Real.rpow_nonneg hv.le _)] using hC v hv
  have hbot : f =O[𝓝[>] 0] (fun v : ℝ => v^(-(1/2:ℝ))) := by
    apply isBigO_iff.mpr
    refine ⟨B,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (le_of_lt hv) _)] using hB v hv
  have hc : ContinuousOn f (Ioi 0) := by
    intro v hv
    have hp : 0 < v^2 := sq_pos_of_pos (show 0 < v from hv)
    exact (Complex.continuous_ofReal.continuousAt.comp
      (((kernel.continuousOn a r ha hr).continuousAt (isOpen_Ioi.mem_nhds hp)).comp
        (f := fun t : ℝ => t^2) (by fun_prop))).continuousWithinAt
  have hl := (mellin_hasDerivAt_of_isBigO_rpow (s := 1) (hc.locallyIntegrableOn measurableSet_Ioi)
    htop (by norm_num) hbot (by norm_num))
  obtain ⟨F,hF,_,hM⟩ := kernel_mellin_analytic kernel ha hr
  have hdiff : DifferentiableAt ℂ M (1/2) :=
    (hF _ (by norm_num : (1/2:ℂ) ∈ {z : ℂ | 0 < z.re})).differentiableAt.congr_of_eventuallyEq (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 0 < (1/2:ℂ).re)] with w hw using (hM w hw).symm)
  have hd : HasDerivAt (mellin f) (deriv M (1/2)/4) 1 := by
    have he : mellin f = fun s => M (s/2)/2 := funext (square_kernel_mellin kernel a r)
    rw [he]
    convert ((hdiff.hasDerivAt.comp 1 ((hasDerivAt_id (1:ℂ)).div_const 2)).div_const 2) using 1 <;> ring
  constructor
  · simpa only [mellin,sub_self,Complex.cpow_zero,one_smul] using square_kernel_mellin kernel a r 1
  refine ⟨?_,?_,?_⟩
  · simpa only [mellin,sub_self,Complex.cpow_zero,one_smul,Complex.real_smul,f] using hl.2.unique hd
  · have h := mellinConvergent_of_isBigO_rpow (s := 1) (hc.locallyIntegrableOn measurableSet_Ioi) htop (by norm_num) hbot (by norm_num)
    simpa only [MellinConvergent,sub_self,Complex.cpow_zero,one_smul,f] using h
  · simpa only [MellinConvergent,sub_self,Complex.cpow_zero,one_smul,Complex.real_smul,f] using hl.1

/-- A single integrable envelope for the second logarithmic moments on
a positive rectangle of kernel parameters. -/
theorem square_log_envelope_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ G : ℝ → ℝ, IntegrableOn G (Ioi 0) ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
      ∀ v : ℝ, 0 < v → (Real.log v)^2*‖(kernel.K a r (v^2):ℂ)‖ ≤ G v := by
  obtain ⟨A,hA,ha⟩ := square_kernel_growth_box kernel ha₀ haa (r₁ := r₁) hr₀ (d := 1/4) (by norm_num)
  obtain ⟨B,hB,hb⟩ := square_kernel_growth_box kernel ha₀ haa (r₁ := r₁) hr₀ (d := 2) (by norm_num)
  let G := fun v : ℝ => if v ≤ 1 then (64*A)*v^(-(1/2:ℝ)) else (64*B)*v^(-(7/4:ℝ))
  have hs : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    constructor
    · rintro (⟨hx,_⟩|hx)
      · exact hx
      · exact lt_trans (zero_lt_one : (0:ℝ)<1) hx
    · intro hx
      exact (le_or_gt x 1).imp (fun h => ⟨hx,h⟩) id
  have hg : IntegrableOn G (Ioi 0) := by
    rw [← hs]
    apply IntegrableOn.union
    · have hi : IntervalIntegrable (fun v : ℝ => v^(-(1/2:ℝ))) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      apply (hi.1.const_mul (64*A)).congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv; simp [G,hv.2]
    · apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(7/4:ℝ) < -1) zero_lt_one).const_mul (64*B)).congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv; simp [G,not_le.mpr (show 1 < v from hv)]
  refine ⟨G,hg,?_⟩
  intro a hₐ r hᵣ v hv
  have hexp (x : ℝ) (hx : 0 ≤ x) : x^2 ≤ 64*Real.exp (x/4) := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ x/8)
      (show x/8 ≤ Real.exp (x/8) by linarith [Real.add_one_le_exp (x/8)]) 2
    rw [sq (Real.exp _),← Real.exp_add,show x/8+x/8=x/4 by ring] at hh
    linarith
  by_cases h : v ≤ 1
  · have hl := hexp (-Real.log v) (neg_nonneg.mpr (Real.log_nonpos hv.le h))
    rw [neg_sq,show -Real.log v/4 = Real.log v * (-(1/4:ℝ)) by ring,← Real.rpow_def_of_pos hv] at hl
    calc
      _ ≤ (64*v^(-(1/4:ℝ)))*(A*v^(-(1/4:ℝ))) := mul_le_mul hl (ha a hₐ r hᵣ v hv) (norm_nonneg _) (by positivity)
      _ = G v := by
        simp only [G,if_pos h]
        rw [show -(1/2:ℝ) = -(1/4:ℝ) + -(1/4:ℝ) by norm_num,Real.rpow_add hv]
        ring
  · have hl := hexp (Real.log v) (Real.log_nonneg (le_of_not_ge h))
    rw [show Real.log v/4 = Real.log v * (1/4:ℝ) by ring,← Real.rpow_def_of_pos hv] at hl
    calc
      _ ≤ (64*v^(1/4:ℝ))*(B*v^(-(2:ℝ))) := mul_le_mul hl (hb a hₐ r hᵣ v hv) (norm_nonneg _) (by positivity)
      _ = G v := by
        simp only [G,if_neg h]
        rw [show -(7/4:ℝ) = (1/4:ℝ) + -(2:ℝ) by norm_num,Real.rpow_add hv]
        ring

private theorem reciprocal_linear_error (x : ℝ) :
    |(if |x| ≤ 1/2 then (1+x)⁻¹ else 0) - (1-x)| ≤ 6*x^2 := by
  split_ifs with h
  · obtain ⟨hl,hu⟩ := abs_le.mp h
    have hd : 0 < 1+x := by linarith
    rw [show (1+x)⁻¹-(1-x) = x^2/(1+x) by field_simp; ring,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x+1/2 by linarith)]
  · have hx : 1/2 < |x| := lt_of_not_ge h
    simp only [zero_sub,abs_neg]
    apply (abs_sub _ _).trans
    rw [abs_one]
    nlinarith [sq_abs x,mul_nonneg (show 0 ≤ |x|-1/2 by linarith) (show 0 ≤ 6*|x|+2 by positivity)]

/-- Expansion of the square-prime density integral, with both omitted
tails included in the error. The central interval is |2 log v / y| ≤ 1/2. -/
theorem square_density_two_terms_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y : ℝ, 0 < y →
      let M := mellin (fun t => (kernel.K a r t:ℂ))
      let density := fun v : ℝ => if |2*Real.log v/y| ≤ 1/2 then
        ((1+2*Real.log v/y)⁻¹:ℝ) • (kernel.K a r (v^2):ℂ) else 0
      ‖(∫ v in Ioi (0:ℝ), density v) - (M (1/2)/2 - deriv M (1/2)/(2*y))‖ ≤ C/y^2 := by
  obtain ⟨G,hG,hb⟩ := square_log_envelope_box kernel ha₀ haa (r₁ := r₁) hr₀
  refine ⟨24*∫ v in Ioi (0:ℝ), G v,?_⟩
  intro a hₐ r hᵣ y hy M density
  let f := fun v : ℝ => (kernel.K a r (v^2):ℂ)
  let linear := fun v : ℝ => f v - (2/(y:ℂ))*((Real.log v:ℂ)*f v)
  obtain ⟨hm,hd,hi,hlog⟩ := square_kernel_log_moments kernel (ha₀.trans_le hₐ.1) (hr₀.trans_le hᵣ.1)
  have hlin : IntegrableOn linear (Ioi 0) := hi.sub (hlog.const_mul _)
  have hmeas : AEStronglyMeasurable density (volume.restrict (Ioi 0)) := by
    have hs : MeasurableSet {v : ℝ | |2*Real.log v/y| ≤ 1/2} := measurableSet_le (by fun_prop) measurable_const
    classical
    have h := ((show Measurable (fun v : ℝ => (1+2*Real.log v/y)⁻¹) by fun_prop).aestronglyMeasurable.smul hi.aestronglyMeasurable).indicator hs
    simpa only [Set.indicator,Set.mem_setOf_eq,density] using h
  have hpoint (v : ℝ) (hv : 0 < v) : ‖density v - linear v‖ ≤ (24/y^2)*G v := by
    let x := 2*Real.log v/y
    have he : density v-linear v = ((if |x| ≤ 1/2 then (1+x)⁻¹ else 0) - (1-x)) • f v := by
      dsimp only [density,linear,x]
      split_ifs <;> simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,
        Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_zero] <;> ring
    rw [he,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ (6*x^2)*‖f v‖ := mul_le_mul_of_nonneg_right (reciprocal_linear_error x) (norm_nonneg _)
      _ = (24/y^2)*((Real.log v)^2*‖f v‖) := by dsimp [x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb a hₐ r hᵣ v hv) (by positivity)
  have hdom := hG.const_mul (24/y^2)
  have hle := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hpoint
  have he := hdom.mono' (hmeas.sub hlin.aestronglyMeasurable) hle
  have hden : IntegrableOn density (Ioi 0) := (he.add hlin).congr (Filter.Eventually.of_forall fun v => sub_add_cancel ..)
  have heq : (∫ v in Ioi (0:ℝ), linear v) = M (1/2)/2 - deriv M (1/2)/(2*y) := by
    rw [show linear = _ from rfl,integral_sub hi (hlog.const_mul _),integral_const_mul,hm,hd]
    ring
  rw [← heq,← integral_sub hden hlin]
  exact ((norm_integral_le_integral_norm _).trans (integral_mono_ae he.norm hdom hle)).trans_eq (by rw [integral_const_mul]; ring)

end FujiiPaper
