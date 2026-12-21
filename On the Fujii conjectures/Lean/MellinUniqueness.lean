import Paper
import IntegerKernels
import Atoms
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Moments.ComplexMGF

namespace FujiiPaper
open ProbabilityTheory MeasureTheory Set Filter Real Complex
open scoped Topology

/-- The logarithm of a positive variable converts Mellin moments near 1 to
exponential moments near 0. Only equality on the common open half-line
is needed; the moments below it may fail to exist. -/
theorem map_eq_of_mgf_on_halfLine {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν)
    {b : ℝ} (hb : b < 0)
    (hXi : Ioi b ⊆ integrableExpSet X μ) (hYi : Ioi b ⊆ integrableExpSet Y ν)
    (hm : EqOn (mgf X μ) (mgf Y ν) (Ioi b)) : μ.map X = ν.map Y := by
  have strip : Convex ℝ {z : ℂ | b < z.re} :=
    (convex_Ioi b : Convex ℝ (Ioi b)).linear_preimage Complex.reLm
  have analyticEq : EqOn (complexMGF X μ) (complexMGF Y ν) {z : ℂ | b < z.re} := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := (0:ℂ))
      (analyticOnNhd_complexMGF.mono (fun z hz => (interior_maximal hXi isOpen_Ioi) hz))
      (analyticOnNhd_complexMGF.mono (fun z hz => (interior_maximal hYi isOpen_Ioi) hz))
      strip.isPreconnected (by simpa using hb)
    have hreal : ∃ᶠ x : ℝ in 𝓝[≠] 0, complexMGF X μ x = complexMGF Y ν x := by
      apply Filter.Eventually.frequently
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)] with x hx
      rw [complexMGF_ofReal, complexMGF_ofReal, hm hx]
    rw [frequently_iff_seq_forall] at hreal ⊢
    obtain ⟨xs,ht,he⟩ := hreal
    refine ⟨fun n => xs n, ?_, he⟩
    rw [tendsto_nhdsWithin_iff] at ht ⊢
    exact ⟨tendsto_ofReal_iff.mpr ht.1, by simpa using ht.2⟩
  have inner_ne_zero (x : ℝ) (h : x ≠ 0) : innerₗ ℝ x ≠ 0 :=
    DFunLike.ne_iff.mpr ⟨x, inner_self_ne_zero.mpr h⟩
  apply MeasureTheory.ext_of_integral_char_eq continuous_probChar probChar_ne_one inner_ne_zero
    continuous_inner (fun w => ?_)
  have h := @analyticEq ((Multiplicative.toAdd w : ℝ) * I) (by simpa using hb)
  simp_rw [complexMGF, mul_assoc, mul_comm I, ← mul_assoc] at h
  simp only [BoundedContinuousFunction.char_apply, innerₗ_apply_apply,
    RCLike.inner_apply, conj_trivial, probChar_apply, ofReal_mul]
  rwa [integral_map hX (AEMeasurable.aestronglyMeasurable <| by fun_prop),
    integral_map hY (AEMeasurable.aestronglyMeasurable <| by fun_prop)]

/-- Real power moments on an open half-line determine any finite measure
carried by the positive axis. This is the uniqueness step for the kernels. -/
theorem measure_eq_of_power_moments {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hp : ∀ᵐ t ∂μ, 0 < t) (hq : ∀ᵐ t ∂ν, 0 < t) {b : ℝ} (hb : b < 0)
    (hi : ∀ s > b, Integrable (fun t : ℝ => t^s) μ ∧ Integrable (fun t : ℝ => t^s) ν)
    (heq : ∀ s > b, (∫ t : ℝ, t^s ∂μ) = ∫ t : ℝ, t^s ∂ν) : μ = ν := by
  have eqpow {m : Measure ℝ} (hm : ∀ᵐ t ∂m, 0 < t) (s : ℝ) :
      (fun t => Real.exp (s * Real.log t)) =ᵐ[m] (fun t : ℝ => t^s) := by
    filter_upwards [hm] with t ht
    rw [Real.rpow_def_of_pos ht, mul_comm]
  have hm := map_eq_of_mgf_on_halfLine (X := Real.log) (Y := Real.log) (μ := μ) (ν := ν)
    Real.measurable_log.aemeasurable Real.measurable_log.aemeasurable hb
    (fun s hs => ((hi s hs).1.congr (eqpow hp s).symm))
    (fun s hs => ((hi s hs).2.congr (eqpow hq s).symm))
    (fun s hs => (integral_congr_ae (eqpow hp s)).trans
      ((heq s hs).trans (integral_congr_ae (eqpow hq s).symm)))
  have inv (m : Measure ℝ) (hm : ∀ᵐ t ∂m, 0 < t) :
      (m.map Real.log).map Real.exp = m := by
    rw [Measure.map_map Real.measurable_exp Real.measurable_log]
    apply Eq.trans _ (Measure.map_id (μ := m))
    apply Measure.map_congr
    filter_upwards [hm] with t ht using Real.exp_log ht
  exact (inv μ hp).symm.trans ((congrArg (Measure.map Real.exp) hm).trans (inv ν hq))

/-- Pointwise Mellin uniqueness for positive continuous densities. -/
theorem positive_density_eq_of_mellin {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hfp : ∀ t > 0, 0 ≤ f t) (hgp : ∀ t > 0, 0 ≤ g t)
    (hi : ∀ s > (-1:ℝ), IntegrableOn (fun t => f t*t^s) (Ioi 0) ∧
      IntegrableOn (fun t => g t*t^s) (Ioi 0))
    (he : ∀ s > (-1:ℝ), (∫ t in Ioi 0, f t*t^s) = ∫ t in Ioi 0, g t*t^s) :
    EqOn f g (Ioi 0) := by
  let m : Measure ℝ := volume.restrict (Ioi 0)
  let density (w : ℝ → ℝ) := fun t => ENNReal.ofReal (w t)
  have hfi : Integrable f m := by simpa [m] using (hi 0 (by norm_num)).1
  have hgi : Integrable g m := by simpa [m] using (hi 0 (by norm_num)).2
  have hab : ∀ᵐ t ∂m, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hh (w : ℝ → ℝ) (hw : Integrable w m) (hp : ∀ t > 0, 0 ≤ w t) (s : ℝ) :
      (Integrable (fun t : ℝ => t^s) (m.withDensity (density w)) ↔
        Integrable (fun t => w t*t^s) m) ∧
      (∫ t : ℝ, t^s ∂(m.withDensity (density w))) = ∫ t, w t*t^s ∂m := by
    have hmeas := hw.aemeasurable.ennreal_ofReal
    have hfin : ∀ᵐ t ∂m, density w t < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
    have hc : (fun t : ℝ => (density w t).toReal • t^s) =ᵐ[m] (fun t => w t*t^s) := by
      filter_upwards [hab] with t ht
      simp [density, ENNReal.toReal_ofReal (hp t ht)]
    exact ⟨(integrable_withDensity_iff_integrable_smul₀' hmeas hfin).trans (integrable_congr hc),
      (integral_withDensity_eq_integral_toReal_smul₀ hmeas hfin _).trans (integral_congr_ae hc)⟩
  letI : IsFiniteMeasure (m.withDensity (density f)) := isFiniteMeasure_withDensity_ofReal hfi.2
  letI : IsFiniteMeasure (m.withDensity (density g)) := isFiniteMeasure_withDensity_ofReal hgi.2
  have hd := measure_eq_of_power_moments
    ((withDensity_absolutelyContinuous m (density f)).ae_le hab)
    ((withDensity_absolutelyContinuous m (density g)).ae_le hab) (by norm_num : (-1:ℝ)<0)
    (fun s hs => ⟨((hh f hfi hfp s).1).2 (hi s hs).1, ((hh g hgi hgp s).1).2 (hi s hs).2⟩)
    (fun s hs => (hh f hfi hfp s).2.trans ((he s hs).trans (hh g hgi hgp s).2.symm))
  have hae := (withDensity_eq_iff_of_sigmaFinite hfi.aemeasurable.ennreal_ofReal
    hgi.aemeasurable.ennreal_ofReal).mp hd
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioi hf hg
  · filter_upwards [hab, hae] with t ht heq
    simpa [density, ENNReal.toReal_ofReal (hfp t ht), ENNReal.toReal_ofReal (hgp t ht)] using
      congrArg ENNReal.toReal heq

/-- The entire first-order slice recovers Fujii's exponential weights. -/
theorem first_order_kernel_eq (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) :
    EqOn (kernel.K a 1) (fun t => Real.exp (-(t^a))) (Ioi 0) := by
  have moment (s : ℝ) (hs : -1 < s) :
      (∫ t in Ioi (0:ℝ), Real.exp (-(t^a)) * t^s) = Real.Gamma ((s+1)/a) / a := by
    simpa only [mul_comm, div_eq_mul_inv, one_mul, mul_one] using integral_rpow_mul_exp_neg_rpow ha hs
  apply positive_density_eq_of_mellin (kernel.continuousOn _ _ ha zero_lt_one)
    (by fun_prop (disch := positivity))
    (fun t ht => (kernel.positive _ _ t ha zero_lt_one ht).le) (fun t _ => (Real.exp_pos _).le)
  · intro s hs
    have h : 0 < s+1 := by linarith
    constructor
    · simpa using (kernel.moments a 1 (s+1) ha zero_lt_one h).1
    · apply Integrable.of_integral_ne_zero
      rw [moment s hs]
      exact (div_pos (Real.Gamma_pos_of_pos (div_pos h ha)) ha).ne'
  · intro s hs
    rw [moment s hs]
    simpa using (kernel.moments a 1 (s+1) ha zero_lt_one (by linarith)).2

theorem order_one_obstruction_of_moments (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) :
    ¬ CompletelyMonotone (fun z => -race kernel a 1 (z ^ (-1/a))) :=
  order_one_obstruction kernel ha (fun _ ht => first_order_kernel_eq kernel ha ht)

theorem unit_kernel_eq_exponential (kernel : MellinFamily) :
    EqOn (kernel.K 1 1) (fun t => Real.exp (-t)) (Ioi 0) := by
  apply positive_density_eq_of_mellin (kernel.continuousOn _ _ zero_lt_one zero_lt_one)
    (by fun_prop) (fun t ht => (kernel.positive _ _ t zero_lt_one zero_lt_one ht).le)
    (fun t _ => (Real.exp_pos _).le)
  · intro s hs
    have h : 0 < s+1 := by linarith
    simpa using And.intro (kernel.moments 1 1 (s+1) zero_lt_one zero_lt_one h).1
      (Real.GammaIntegral_convergent h)
  · intro s hs
    have h : 0 < s+1 := by linarith
    simpa using (kernel.moments 1 1 (s+1) zero_lt_one zero_lt_one h).2.trans
      (by simpa using Real.Gamma_eq_integral h)

/-- The unit kernel identification in the integer-order transfer now follows
from the defining moments alone. -/
theorem integerSlice_of_unit_sign_and_recursion (kernel : MellinFamily)
    (hrec : IntegerKernelRecursion kernel)
    (hbase : (∀ X > 0, race kernel 1 1 X < 0) ∧ Tendsto (race kernel 1 1) atTop atBot) :
    IntegerSlice kernel :=
  integerSlice_of_first_order kernel (fun _ ht => unit_kernel_eq_exponential kernel ht) hrec hbase

/-- One step of the convolution recursion, from the defining Mellin transform
and monotonicity at the preceding order. -/
theorem convolution_step_of_antitone (kernel : MellinFamily) {r : ℝ} (hr : 0 < r)
    (hm : AntitoneOn (kernel.K 1 r) (Ioi 0)) :
    EqOn (kernel.K 1 (r+1)) (fun z =>
      ∫ v in Ioi (0:ℝ), Real.exp (-v) * kernel.K 1 r (z/v) / v) (Ioi 0) := by
  have hr' : 0 < r+1 := by linarith
  apply positive_density_eq_of_mellin (kernel.continuousOn _ _ zero_lt_one hr')
    (continuousOn_exponential_convolution kernel hr hm)
    (fun z hz => (kernel.positive _ _ _ zero_lt_one hr' hz).le)
  · intro z hz
    apply setIntegral_nonneg measurableSet_Ioi
    intro v hv
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le
      (kernel.positive _ _ _ zero_lt_one hr (div_pos hz hv)).le) hv.le
  · intro s hs
    have h : 0 < s+1 := by linarith
    constructor
    · simpa using (kernel.moments 1 (r+1) (s+1) zero_lt_one hr' h).1
    · apply Integrable.of_integral_ne_zero
      have he := convolution_kernel_mellin kernel hr h
      simp only [add_sub_cancel_right] at he
      rw [he]
      exact (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos h) _).ne'
  · intro s hs
    have h : 0 < s+1 := by linarith
    simpa using ((kernel.moments 1 (r+1) (s+1) zero_lt_one hr' h).2.trans
      (by simpa using (convolution_kernel_mellin kernel hr h).symm))

/-- Monotonicity passes from a positive kernel to its convolution with the
exponential. Mellin uniqueness supplies the pointwise integral identity. -/
theorem antitone_convolution_step (kernel : MellinFamily) {r : ℝ} (hr : 0 < r)
    (hm : AntitoneOn (kernel.K 1 r) (Ioi 0)) :
    AntitoneOn (kernel.K 1 (r+1)) (Ioi 0) := by
  have h := convolution_step_of_antitone kernel hr hm
  have hi (z : ℝ) (hz : 0 < z) :
      IntegrableOn (fun v => Real.exp (-v) * kernel.K 1 r (z/v) / v) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    exact ((h hz).symm.trans_ne (kernel.positive _ _ _ zero_lt_one (by linarith) hz).ne')
  intro x hx y hy hxy
  rw [h hx, h hy]
  apply setIntegral_mono_on (hi y hy) (hi x hx) measurableSet_Ioi
  intro v hv
  have hp : 0 < v := hv
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hm (show 0 < x/v from div_pos hx hp) (show 0 < y/v from div_pos hy hp)
      (div_le_div_of_nonneg_right hxy hp.le)) (Real.exp_pos _).le) hp.le

theorem integer_kernel_recursion (kernel : MellinFamily) : IntegerKernelRecursion kernel := by
  have hm (k : ℕ) (hk : 1 ≤ k) : AntitoneOn (kernel.K 1 (k:ℝ)) (Ioi 0) := by
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [Nat.cast_one]
      intro x hx y hy hxy
      rw [unit_kernel_eq_exponential kernel hx, unit_kernel_eq_exponential kernel hy]
      exact Real.exp_le_exp.mpr (neg_le_neg hxy)
    | succ k hk ih =>
      simpa using antitone_convolution_step kernel
        (show 0 < (k:ℝ) by exact_mod_cast (by omega : 0 < k)) ih
  intro k hk z hz
  simpa using convolution_step_of_antitone kernel
    (show 0 < (k:ℝ) by exact_mod_cast (by omega : 0 < k)) (hm k hk) hz

theorem integerSlice_of_unit_sign (kernel : MellinFamily)
    (hbase : (∀ X > 0, race kernel 1 1 X < 0) ∧ Tendsto (race kernel 1 1) atTop atBot) :
    IntegerSlice kernel :=
  integerSlice_of_unit_sign_and_recursion kernel (integer_kernel_recursion kernel) hbase

/-- On bounded positive scales the positive prime class at the largest scale
dominates the entire signed race. A negative limit thus gives a global bound. -/
theorem exponential_race_bounded_of_atBot (kernel : MellinFamily) {a : ℝ} (ha : 0 < a)
    (h : Tendsto (race kernel a 1) atTop atBot) : ∃ B, ∀ X > 0, race kernel a 1 X ≤ B := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h.eventually (eventually_le_atBot (0:ℝ)))
  let U := max T 1
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let weight := fun (X : ℝ) (n : ℕ) => Real.exp (-(((n:ℝ)/X)^a))
  refine ⟨∑' p : {p : ℕ // p.Prime ∧ p % 4 = 1}, weight U p.val, ?_⟩
  intro X hX
  by_cases hx : X ≤ U
  · have he (n : ℕ) (hn : n.Prime) : kernel.K a 1 ((n:ℝ)/X) = weight X n :=
      first_order_kernel_eq kernel ha (show 0 < (n:ℝ)/X from
        div_pos (by exact_mod_cast hn.pos) hX)
    unfold race
    simp_rw [show ∀ p : {p : ℕ // p.Prime ∧ p % 4 = 1}, kernel.K a 1 ((p.val:ℝ)/X) =
      weight X p.val from fun p => he _ p.property.1,
      show ∀ p : {p : ℕ // p.Prime ∧ p % 4 = 3}, kernel.K a 1 ((p.val:ℝ)/X) =
      weight X p.val from fun p => he _ p.property.1]
    apply le_trans (sub_le_self _ (tsum_nonneg (fun _ => (Real.exp_pos _).le)))
    apply (exponential_class_summable 1 ha hX).tsum_le_tsum _ (exponential_class_summable 1 ha hU)
    intro p
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hX hx) ha.le))
  · exact (hT X ((le_max_left T 1).trans (le_of_not_ge hx))).trans
      (tsum_nonneg (fun _ => (Real.exp_pos _).le))

/-- A scalar positive dilation identity lifts to the signed prime race. Both
prime classes are absolutely integrable before their difference is taken. -/
theorem exponential_race_dilation (kernel : MellinFamily) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (scale : Ω → ℝ) (hscale : ∀ᵐ w ∂μ, 0 < scale w)
    (hweight : ∀ t > 0, Real.exp (-(t^a)) =
      ∫ w, Real.exp (-((t/scale w)^b)) ∂μ) {X : ℝ} (hX : 0 < X) :
    Integrable (fun w => race kernel b 1 (X * scale w)) μ ∧
      race kernel a 1 X = ∫ w, race kernel b 1 (X * scale w) ∂μ := by
  let classSum (r : ℕ) (d Y : ℝ) := ∑' p : {p : ℕ // p.Prime ∧ p % 4 = r},
    kernel.K d 1 ((p.val:ℝ)/Y)
  have hclass (r : ℕ) (p₀ : {p : ℕ // p.Prime ∧ p % 4 = r}) :
      Integrable (fun w => classSum r b (X * scale w)) μ ∧
      (∫ w, classSum r b (X * scale w) ∂μ) = classSum r a X := by
    let term := fun (p : {p : ℕ // p.Prime ∧ p % 4 = r}) (w : Ω) =>
      kernel.K b 1 ((p.val:ℝ)/(X * scale w))
    have hp (p : {p : ℕ // p.Prime ∧ p % 4 = r}) : 0 < (p.val:ℝ) := by exact_mod_cast p.property.1.pos
    have he (p) : (∫ w, term p w ∂μ) = Real.exp (-(((p.val:ℝ)/X)^a)) := by
      rw [hweight _ (div_pos (hp p) hX)]
      apply integral_congr_ae
      filter_upwards [hscale] with w hw
      dsimp [term]
      rw [← div_div]
      exact first_order_kernel_eq kernel hb (show 0 < (p.val:ℝ)/X/scale w from div_pos (div_pos (hp p) hX) hw)
    have hi (p) : Integrable (term p) μ := Integrable.of_integral_ne_zero
      ((he p).trans_ne (Real.exp_pos _).ne')
    have hh (p) : (∫ w, ‖term p w‖ ∂μ) = Real.exp (-(((p.val:ℝ)/X)^a)) := by
      refine Eq.trans (integral_congr_ae ?_) (he p)
      filter_upwards [hscale] with w hw
      exact Real.norm_of_nonneg (kernel.positive _ _ _ hb zero_lt_one
        (div_pos (hp p) (mul_pos hX hw))).le
    have hs := exponential_class_summable r ha hX
    have swap := integral_tsum_of_summable_integral_norm hi (hs.congr (fun p => (hh p).symm))
    have eq : (∫ w, classSum r b (X * scale w) ∂μ) =
        ∑' p : {p : ℕ // p.Prime ∧ p % 4 = r}, Real.exp (-(((p.val:ℝ)/X)^a)) := by
      exact swap.symm.trans (tsum_congr he)
    constructor
    · apply Integrable.of_integral_ne_zero
      rw [eq]
      exact (hs.tsum_pos (fun _ => (Real.exp_pos _).le) p₀ (Real.exp_pos _)).ne'
    · exact eq.trans (tsum_congr (fun p => (first_order_kernel_eq kernel ha
        (show 0 < (p.val:ℝ)/X from div_pos (hp p) hX)).symm))
  have h₁ := hclass 1 ⟨5, by decide⟩
  have h₃ := hclass 3 ⟨3, by decide⟩
  refine ⟨h₁.1.sub h₃.1, ?_⟩
  change classSum 1 a X - classSum 3 a X = ∫ w, classSum 1 b (X * scale w) - classSum 3 b (X * scale w) ∂μ
  rw [integral_sub h₁.1 h₃.1, h₁.2, h₃.2]

/-- The same scalar identity transfers both conclusions on the negative
side of the exponential transition, including strictness at finite scales. -/
theorem exponential_negative_phase_transfer (kernel : MellinFamily) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (scale : Ω → ℝ) (hscale : ∀ᵐ w ∂μ, 0 < scale w)
    (hweight : ∀ t > 0, Real.exp (-(t^a)) = ∫ w, Real.exp (-((t/scale w)^b)) ∂μ)
    (hsign : ∀ X > 0, race kernel b 1 X < 0) (hlim : Tendsto (race kernel b 1) atTop atBot) :
    (∀ X > 0, race kernel a 1 X < 0) ∧ Tendsto (race kernel a 1) atTop atBot := by
  have hm := fun X (hX : 0 < X) => exponential_race_dilation kernel ha hb μ scale hscale hweight hX
  constructor
  · intro X hX
    have hp : ∀ᵐ w ∂μ, 0 < -race kernel b 1 (X * scale w) :=
      hscale.mono (fun w hw => neg_pos.mpr (hsign _ (mul_pos hX hw)))
    have hnn := hp.mono (fun _ hw => hw.le)
    have hpos : 0 < ∫ w, -race kernel b 1 (X * scale w) ∂μ := by
      refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
      intro he
      have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (hm X hX).1.neg).mp he.symm
      obtain ⟨w, hw, hzero⟩ := (hp.and hz).exists
      exact hw.ne' hzero
    rwa [integral_neg, neg_pos, ← (hm X hX).2] at hpos
  · exact dilation_average_atBot μ hlim (fun t ht => (hsign t ht).le) hscale
      (fun X hX => (hm X hX).1) (fun X hX => (hm X hX).2)

/-- The unconditional contradiction at 45, given the stable dilation identity,
the Hardy–Littlewood–Landau implication and the critical-line conclusions. -/
theorem failure45_of_dilation_identity (kernel : MellinFamily)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (scale : Ω → ℝ) (hscale : ∀ᵐ w ∂μ, 0 < scale w)
    (hweight : ∀ t > 0, Real.exp (-(t^(1:ℝ))) =
      ∫ w, Real.exp (-((t/scale w)^(45:ℝ))) ∂μ)
    (hlandau : Tendsto (race kernel 1 1) atTop atBot → BetaCriticalLine)
    (hconditional : BetaCriticalLine → PaperConclusions kernel) :
    ¬ Tendsto (race kernel 45 1) atTop atBot := by
  apply failure45_of_first_order_transfer kernel _ hlandau hconditional
  intro h
  obtain ⟨B, hB⟩ := exponential_race_bounded_of_atBot kernel (by norm_num) h
  have hmean := fun (X : ℝ) (hX : 0 < X) =>
    exponential_race_dilation kernel zero_lt_one (by norm_num : (0:ℝ) < 45) μ scale hscale hweight hX
  exact dilation_average_atBot μ h hB hscale (fun X hX => (hmean X hX).1) (fun X hX => (hmean X hX).2)

end FujiiPaper
