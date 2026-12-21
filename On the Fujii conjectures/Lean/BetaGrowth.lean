import BetaRightBounds
import Mathlib.NumberTheory.LSeries.SumCoeff

open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace FujiiPaper
noncomputable section

private def partialValue (k : ZMod 4) : ℤ := if k = 1 ∨ k = 2 then 1 else 0

theorem beta_partial_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (ZMod.χ₄ (k : ZMod 4) : ℂ) =
      if (n : ZMod 4) = 1 ∨ (n : ZMod 4) = 2 then 1 else 0 := by
  suffices h : ∑ k ∈ Finset.Icc 1 n, ZMod.χ₄ (k : ZMod 4) = partialValue n by
    have hc := congrArg (fun m : ℤ => (m:ℂ)) h
    simpa [partialValue, apply_ite] using hc
  induction n with
  | zero => decide
  | succ n ih =>
    have hI : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hI, Finset.sum_insert (by simp), ih]
    have h (k : ZMod 4) : ZMod.χ₄ (k+1) + partialValue k = partialValue (k+1) := by
      fin_cases k <;> decide
    simpa using h n

private def betaStep (t : ℝ) : ℂ :=
  (Ioi (1:ℝ)).indicator (fun x => ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ZMod.χ₄ (k:ZMod 4):ℂ)) t

private theorem betaStep_norm (t : ℝ) : ‖betaStep t‖ ≤ 1 := by
  unfold betaStep
  by_cases ht : t ∈ Ioi (1:ℝ)
  · rw [indicator_of_mem ht, beta_partial_sum]
    split <;> simp
  · rw [indicator_of_notMem ht]; simp

private theorem betaStep_measurable : Measurable betaStep := by
  apply Measurable.indicator _ measurableSet_Ioi
  exact (measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (ZMod.χ₄ (k:ZMod 4):ℂ))).comp
    (by fun_prop)

private theorem betaStep_mellin_differentiable {s : ℂ} (hs : s.re < 0) :
    DifferentiableAt ℂ (mellin betaStep) s := by
  apply mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := s.re-1) _ _ hs _ (by linarith)
  · apply ((locallyIntegrable_const (1:ℂ)).locallyIntegrableOn (Ioi (0:ℝ))).mono betaStep_measurable.aestronglyMeasurable
    exact Eventually.of_forall (fun t => by simpa using betaStep_norm t)
  · apply isBigO_of_le _
    intro t
    simpa using betaStep_norm t
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t (ht : t < 1)
    have h : t ∉ Ioi (1:ℝ) := not_lt.mpr (le_of_lt ht)
    simp [betaStep, h]

private theorem betaStep_mellin (s : ℂ) :
    mellin betaStep (-s) = ∫ t in Ioi (1:ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ZMod.χ₄ (k:ZMod 4):ℂ)) * (t:ℂ)^(-(s+1)) := by
  rw [mellin]
  calc
    _ = ∫ t in Ioi (0:ℝ), (Ioi (1:ℝ)).indicator
        (fun x : ℝ => (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ZMod.χ₄ (k:ZMod 4):ℂ)) *
          (x:ℂ)^(-(s+1))) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      by_cases ht : t ∈ Ioi (1:ℝ) <;>
        simp [betaStep, ht, smul_eq_mul, mul_comm, neg_add_rev, sub_eq_add_neg, add_comm]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))]

private theorem betaStep_initial {s : ℂ} (hs : 1 < s.re) :
    dirichletBeta s = s * mellin betaStep (-s) := by
  rw [dirichletBeta, ZMod.LFunction_eq_LSeries _ hs, betaStep_mellin]
  apply LSeries_eq_mul_integral _ (r := 0) le_rfl (by linarith)
    (ZMod.LSeriesSummable_of_one_lt_re (fun k : ZMod 4 => (ZMod.χ₄ k : ℂ)) hs)
  apply isBigO_of_le _
  intro n
  rw [beta_partial_sum]
  split <;> simp

private theorem betaStep_formula {s : ℂ} (hs : 0 < s.re) :
    dirichletBeta s = s * mellin betaStep (-s) := by
  let U := {z : ℂ | 0 < z.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hg : DifferentiableOn ℂ (fun z => z * mellin betaStep (-z)) U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_id.mul
    exact (betaStep_mellin_differentiable (s := -z) (neg_neg_of_pos hz)).comp z
      (differentiableAt_id.neg : DifferentiableAt ℂ (fun y : ℂ => -y) z)
  have hnear : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 1 < (2:ℂ).re))
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (f := dirichletBeta) (fun z _ => dirichletBeta_entire z)
    (hg.analyticOnNhd hopen) ((convex_Ioi (0:ℝ)).linear_preimage Complex.reLm).isPreconnected
    (by norm_num [U] : (2:ℂ) ∈ U) (hnear.mono (fun z hz => betaStep_initial hz)) hs

theorem dirichletBeta_growth {s : ℂ} (hs : 0 < s.re) :
    ‖dirichletBeta s‖ ≤ ‖s‖ / s.re := by
  rw [betaStep_formula hs, norm_mul, betaStep_mellin, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
  have ha : -(s.re+1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Ioi (1:ℝ), t^(-(s.re+1)) := by
      apply norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt ha zero_lt_one)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < t),
        Complex.neg_re, Complex.add_re, Complex.one_re, beta_partial_sum]
      split <;> simp [Real.rpow_nonneg (by linarith : 0 ≤ t)]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt ha zero_lt_one]
      simp [show -(s.re+1)+1 = -s.re by ring, one_div]

end
end FujiiPaper
