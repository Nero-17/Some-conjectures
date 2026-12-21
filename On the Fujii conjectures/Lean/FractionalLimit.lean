import FractionalEuler
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open MeasureTheory Filter Set Real
open scoped Topology ENNReal

namespace FujiiPaper
noncomputable section

private theorem measurable_log_scale (r : ℝ) (n : ℕ) :
    Measurable (fun w => log (fractionalEulerScale r n w)) := by
  unfold fractionalEulerScale
  fun_prop

/-- The logarithmic law puts truncations of different dimensions on one space. -/
def fractionalLogLaw {r : ℝ} (hr : 0 < r) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(fractionalEulerLaw r n).map (fun w => log (fractionalEulerScale r n w)), by
    letI := fractionalEulerLaw_probability hr n
    exact Measure.isProbabilityMeasure_map (measurable_log_scale r n).aemeasurable⟩

theorem fractionalLogLaw_tight {r : ℝ} (hr : 0 < r) :
    IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range (fractionalLogLaw hr)} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases ht : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun _ _ => ht ▸ le_top⟩
  obtain ⟨B, hB⟩ := fractionalEuler_log_tail hr (δ := 1/2) (by norm_num) (by norm_num)
  have hlim : Tendsto (fun x : ℝ => B * exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul B
  obtain ⟨x, hx⟩ := (hlim.eventually_lt_const (ENNReal.toReal_pos hε.ne' ht)).exists
  refine ⟨Icc (-(2*x)) (2*x), isCompact_Icc, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  change ((fractionalEulerLaw r n).map _) _ ≤ ε
  rw [Measure.map_apply (measurable_log_scale r n) measurableSet_Icc.compl]
  letI := fractionalEulerLaw_probability hr n
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ht).mp
  calc
    _ ≤ (fractionalEulerLaw r n).real {w | 2*x ≤ |log (fractionalEulerScale r n w)|} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro w hw
      change ¬ (_ ≤ _ ∧ _ ≤ _) at hw
      change 2*x ≤ |log (fractionalEulerScale r n w)|
      by_contra! h
      exact hw ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
    _ ≤ _ := hB n (2*x)
    _ ≤ ε.toReal := by convert hx.le using 1; ring_nf

/-- Every positive order has a subsequential weak limit on the logarithmic scale. -/
theorem fractionalLogLaw_exists_limit {r : ℝ} (hr : 0 < r) :
    ∃ μ : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => fractionalLogLaw hr (φ n)) atTop (𝓝 μ) := by
  have hc := isCompact_closure_of_isTightMeasureSet (fractionalLogLaw_tight hr)
  obtain ⟨μ, _, φ, hφ, hμ⟩ := hc.tendsto_subseq
    (fun n => subset_closure (mem_range_self (f := fractionalLogLaw hr) n))
  exact ⟨μ, φ, hφ, hμ⟩

private theorem integral_le_of_weak_limit {ν : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hν : Tendsto ν atTop (𝓝 μ)) {f : ℝ → ℝ}
    (hc : Continuous f) (hn : 0 ≤ f) (hi : ∀ n, Integrable f (ν n : Measure ℝ))
    {A : ℝ} (ha : Tendsto (fun n => ∫ x, f x ∂(ν n : Measure ℝ)) atTop (𝓝 A)) :
    Integrable f (μ : Measure ℝ) ∧ (∫ x, f x ∂(μ : Measure ℝ)) ≤ A := by
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hc hn (fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG)
  have hlim : Tendsto (fun n => ENNReal.ofReal (∫ x, f x ∂(ν n : Measure ℝ)))
      atTop (𝓝 (ENNReal.ofReal A)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha
  have eqn (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ hn)
  simp_rw [← eqn] at h
  rw [hlim.liminf_eq] at h
  have hf := (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable (ae_of_all _ hn)).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨hf, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hn)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (le_of_tendsto_of_tendsto' tendsto_const_nhds ha
    fun n => integral_nonneg hn)).mp h

private theorem logLaw_moment {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    (∫ x, exp ((s-1)*x) ∂(fractionalLogLaw hr n : Measure ℝ)) =
      exp (r*(BohrMollerup.logGammaSeq s n - BohrMollerup.logGammaSeq 1 n)) := by
  change (∫ x, _ ∂((fractionalEulerLaw r n).map _)) = _
  rw [integral_map (measurable_log_scale r n).aemeasurable (by fun_prop)]
  convert fractionalEulerScale_moment hr hs n using 1
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    dsimp only
    rw [Real.rpow_def_of_pos (show 0 < fractionalEulerScale r n w from exp_pos _), mul_comm]

private theorem logLaw_moment_tendsto {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun n => ∫ x, exp ((s-1)*x) ∂(fractionalLogLaw hr n : Measure ℝ))
      atTop (𝓝 (Gamma s ^ r)) := by
  simpa only [logLaw_moment hr hs, fractionalEulerScale_moment hr hs] using
    fractionalEulerScale_moments_tendsto hr hs

private theorem exponential_majorant (s d R x : ℝ) (hd : 0 < d) :
    exp ((s-1)*x) ≤ exp (|s-1| *R) + exp (-(d*R)) *
      (exp ((s+d-1)*x) + exp ((s-d-1)*x)) := by
  rcases le_or_gt |x| R with hx | hx
  · have h := (le_abs_self ((s-1)*x)).trans
        ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
    exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_right (by positivity))
  rw [mul_add, ← exp_add, ← exp_add]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    have h' : exp ((s-1)*x) ≤ exp (-(d*R)+(s+d-1)*x) :=
      exp_le_exp.mpr (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hx.le)])
    linarith [exp_pos (|s-1| *R), exp_pos (-(d*R)+(s-d-1)*x)]
  · rw [abs_of_nonpos h] at hx
    have h' : exp ((s-1)*x) ≤ exp (-(d*R)+(s-d-1)*x) :=
      exp_le_exp.mpr (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hx.le)])
    linarith [exp_pos (|s-1| *R), exp_pos (-(d*R)+(s+d-1)*x)]

/-- The same weak limit realizes every positive real Mellin parameter. -/
theorem fractionalLogLaw_limit_moments {r : ℝ} (hr : 0 < r) {μ : ProbabilityMeasure ℝ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hμ : Tendsto (fun n => fractionalLogLaw hr (φ n)) atTop (𝓝 μ))
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => exp ((s-1)*x)) (μ : Measure ℝ) ∧
      (∫ x, exp ((s-1)*x) ∂(μ : Measure ℝ)) = Gamma s ^ r := by
  let ν := fun n => (fractionalLogLaw hr (φ n) : Measure ℝ)
  let F := fun (u x : ℝ) => exp ((u-1)*x)
  have fi (u : ℝ) (hu : 0 < u) (n : ℕ) : Integrable (F u) (ν n) :=
    Integrable.of_integral_ne_zero ((logLaw_moment hr hu (φ n)).trans_ne (exp_pos _).ne')
  have fl (u : ℝ) (hu : 0 < u) : Tendsto (fun n => ∫ x, F u x ∂(ν n)) atTop (𝓝 (Gamma u ^ r)) :=
    (logLaw_moment_tendsto hr hu).comp hφ.tendsto_atTop
  have bound (u : ℝ) (hu : 0 < u) := integral_le_of_weak_limit hμ
    (f := F u) (by dsimp [F]; fun_prop) (fun x => (exp_pos _).le) (fi u hu) (fl u hu)
  refine ⟨(bound s hs).1, le_antisymm (bound s hs).2 ?_⟩
  let d := s/2
  have hd : 0 < d := half_pos hs
  have hp : 0 < s+d := by linarith
  have hm : 0 < s-d := by dsimp [d]; linarith
  let A := Gamma (s+d)^r + Gamma (s-d)^r
  have lower (R : ℝ) : Gamma s ^ r ≤ (∫ x, F s x ∂(μ : Measure ℝ)) + exp (-(d*R))*A := by
    let C := exp (|s-1| *R)
    let b := exp (-(d*R))
    let g := fun x => C + b * (F (s+d) x + F (s-d) x) - F s x
    have form (ρ : ProbabilityMeasure ℝ) (i₁ : Integrable (F (s+d)) (ρ : Measure ℝ))
        (i₂ : Integrable (F (s-d)) (ρ : Measure ℝ)) (i₃ : Integrable (F s) (ρ : Measure ℝ)) :
        Integrable g (ρ : Measure ℝ) ∧
        (∫ x, g x ∂(ρ : Measure ℝ)) = C + b * ((∫ x, F (s+d) x ∂(ρ : Measure ℝ)) +
          ∫ x, F (s-d) x ∂(ρ : Measure ℝ)) - ∫ x, F s x ∂(ρ : Measure ℝ) := by
      have ib : Integrable (fun x => b * (F (s+d) x + F (s-d) x)) (ρ : Measure ℝ) :=
        (i₁.add i₂).const_mul b
      have ic : Integrable (fun x => C + b * (F (s+d) x + F (s-d) x)) (ρ : Measure ℝ) :=
        (integrable_const (μ := (ρ : Measure ℝ)) C).add ib
      refine ⟨ic.sub i₃, ?_⟩
      dsimp only [g]
      rw [integral_sub ic i₃, integral_add (integrable_const C) ib, integral_const_mul,
        integral_add i₁ i₂, integral_const]
      simp
    have hn n := form _ (fi _ hp n) (fi _ hm n) (fi _ hs n)
    have hl : Tendsto (fun n => ∫ x, g x ∂(ν n)) atTop (𝓝 (C + b*A - Gamma s^r)) := by
      apply ((tendsto_const_nhds.add (((fl _ hp).add (fl _ hm)).const_mul b)).sub (fl _ hs)).congr'
      exact Eventually.of_forall fun n => (hn n).2.symm
    have hg := (integral_le_of_weak_limit hμ (f := g) (by dsimp [g,F]; fun_prop)
      (fun x => sub_nonneg.mpr (exponential_majorant s d R x hd)) (fun n => (hn n).1) hl).2
    rw [(form μ (bound _ hp).1 (bound _ hm).1 (bound _ hs).1).2] at hg
    have hnn : 0 ≤ b * ((∫ x, F (s+d) x ∂(μ : Measure ℝ)) + ∫ x, F (s-d) x ∂(μ : Measure ℝ)) :=
      mul_nonneg (exp_pos _).le (add_nonneg (integral_nonneg fun _ => (exp_pos _).le)
        (integral_nonneg fun _ => (exp_pos _).le))
    change _ ≤ _ + b*A
    linarith
  have mul_lim : Tendsto (fun R : ℝ => d*R) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [eventually_ge_atTop (z/d)] with R hR
    exact (div_le_iff₀ hd).mp hR |>.trans_eq (mul_comm R d)
  have decay : Tendsto (fun R : ℝ => exp (-(d*R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp mul_lim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := ∫ x, F s x ∂(μ : Measure ℝ))).add (decay.mul_const A))
    lower

/-- A single probability on the positive half-line has all the prescribed Mellin moments. -/
theorem exists_fractional_mellin_measure {r : ℝ} (hr : 0 < r) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Ioi 0) = 1 ∧ ∀ s : ℝ, 0 < s →
      Integrable (fun t : ℝ => t^(s-1)) ν ∧ (∫ t : ℝ, t^(s-1) ∂ν) = Gamma s ^ r := by
  obtain ⟨μ, φ, hφ, hμ⟩ := fractionalLogLaw_exists_limit hr
  refine ⟨(μ : Measure ℝ).map Real.exp, Measure.isProbabilityMeasure_map (by fun_prop), ?_, ?_⟩
  · rw [Measure.map_apply continuous_exp.measurable measurableSet_Ioi]
    simp [Set.preimage, exp_pos]
  · intro s hs
    have h := fractionalLogLaw_limit_moments hr hφ hμ hs
    have eqf : (fun t : ℝ => t^(s-1)) ∘ Real.exp = (fun x => exp ((s-1)*x)) := by
      funext x
      simp only [Function.comp_apply, ← exp_mul, mul_comm x]
    refine ⟨(integrable_map_measure (by fun_prop) continuous_exp.measurable.aemeasurable).mpr
      (eqf ▸ h.1), ?_⟩
    rw [integral_map continuous_exp.measurable.aemeasurable (by fun_prop)]
    simpa only [← exp_mul, mul_comm (s-1)] using h.2

end
end FujiiPaper
