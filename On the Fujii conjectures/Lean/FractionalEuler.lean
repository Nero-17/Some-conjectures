import GammaDilation
import KernelConstruction

open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace FujiiPaper
noncomputable section

/-- An exponential tilt of a Gamma coordinate changes its rate from b to b+v. -/
theorem gamma_rate_laplace {r b v : ℝ} (hr : 0 < r) (hb : 0 < b) (hv : 0 < b+v) :
    (∫ x : ℝ, exp (-(v*x)) ∂gammaMeasure r b) = (b/(b+v))^r := by
  rw [gammaMeasure,integral_withDensity_eq_integral_toReal_smul₀]
  · have he (x : ℝ) : (gammaPDF r b x).toReal • exp (-(v*x)) =
        (Ici (0:ℝ)).indicator (fun t => (b^r/Gamma r)*(t^(r-1)*exp (-((b+v)*t)))) x := by
      by_cases hx : 0 ≤ x
      · rw [indicator_of_mem (show x ∈ Ici (0:ℝ) from hx),gammaPDF_of_nonneg hx,ENNReal.toReal_ofReal (by positivity)]
        simp only [smul_eq_mul,add_mul,neg_add,exp_add]
        ring
      · simp [indicator_of_notMem (show x ∉ Ici (0:ℝ) from hx),gammaPDF_of_neg (lt_of_not_ge hx)]
    simp_rw [he]
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
      integral_rpow_mul_exp_neg_mul_Ioi hr hv,div_rpow zero_le_one hv.le,one_rpow,
      div_rpow hb.le hv.le]
    field_simp [(Gamma_pos_of_pos hr).ne']
  · exact (measurable_gammaPDFReal r b).ennreal_ofReal.aemeasurable
  · exact .of_forall fun _ => ENNReal.ofReal_lt_top

/-- The finite Euler approximation uses independent Gamma coordinates with
shape r and rates 1 through n+1, followed by a deterministic log shift. -/
def fractionalEulerLaw (r : ℝ) (n : ℕ) : Measure (Fin (n+1) → ℝ) :=
  Measure.pi (fun j => gammaMeasure r (1+(j.val:ℝ)))

theorem fractionalEulerLaw_probability {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IsProbabilityMeasure (fractionalEulerLaw r n) := by
  letI (j : Fin (n+1)) : IsProbabilityMeasure (gammaMeasure r (1+(j.val:ℝ))) :=
    isProbabilityMeasure_gammaMeasure hr (by positivity)
  unfold fractionalEulerLaw
  infer_instance

def fractionalEulerScale (r : ℝ) (n : ℕ) (w : Fin (n+1) → ℝ) : ℝ :=
  exp (r*log n - ∑ j, w j)

theorem fractionalEulerScale_moment {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    (∫ w, (fractionalEulerScale r n w)^(s-1) ∂fractionalEulerLaw r n) =
      exp (r*(BohrMollerup.logGammaSeq s n - BohrMollerup.logGammaSeq 1 n)) := by
  let μ := fun j : Fin (n+1) => gammaMeasure r (1+(j.val:ℝ))
  letI (j : Fin (n+1)) : IsProbabilityMeasure (μ j) := isProbabilityMeasure_gammaMeasure hr (by positivity)
  have he (w : Fin (n+1) → ℝ) : (fractionalEulerScale r n w)^(s-1) =
      exp (r*log n*(s-1)) * ∏ j, exp (-((s-1)*w j)) := by
    rw [fractionalEulerScale,← Real.exp_mul,← Real.exp_sum,← Real.exp_add]
    congr 1
    simp only [Finset.sum_neg_distrib,← Finset.mul_sum]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  let spaces (j : Fin (n+1)) : MeasureSpace ℝ := ⟨μ j⟩
  have sig (j : Fin (n+1)) : SigmaFinite (spaces j).volume := by change SigmaFinite (μ j); infer_instance
  have hprod := @integral_fin_nat_prod_eq_prod ℝ _ (n+1) (fun _ => ℝ) _ (fun j => (spaces j).volume) sig
    (fun _ (x : ℝ) => exp (-((s-1)*x)))
  change _ * (∫ w, ∏ j, exp (-((s-1)*w j)) ∂Measure.pi μ) = _
  refine (congrArg (fun b : ℝ => exp (r*log n*(s-1))*b) hprod).trans ?_
  have hj (j : Fin (n+1)) : (∫ t, exp (-((s-1)*t)) ∂(spaces j).volume) =
      exp (r*(log (1+(j.val:ℝ))-log (s+j.val))) := by
    have hpos : 0 < s+(j.val:ℝ) := by positivity
    rw [show (spaces j).volume = gammaMeasure r (1+(j.val:ℝ)) from rfl,
      gamma_rate_laplace (b := 1+(j.val:ℝ)) (v := s-1) hr (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j.val]),
      show 1+(j.val:ℝ)+(s-1) = s+j.val by ring,Real.rpow_def_of_pos (div_pos (by positivity) hpos),
      Real.log_div (by positivity) hpos.ne',mul_comm]
  simp_rw [hj]
  rw [← Real.exp_sum,← Real.exp_add]
  congr 1
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i : ℕ => log (1+(i:ℝ))-log (s+i))]
  simp only [BohrMollerup.logGammaSeq,one_mul,Finset.sum_sub_distrib]
  ring

theorem fractionalEulerScale_moments_tendsto {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun n => ∫ w, (fractionalEulerScale r n w)^(s-1) ∂fractionalEulerLaw r n)
      atTop (𝓝 (Gamma s ^ r)) := by
  simp_rw [fractionalEulerScale_moment hr hs]
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    (((BohrMollerup.tendsto_log_gamma hs).sub (BohrMollerup.tendsto_log_gamma zero_lt_one)).const_mul r)
  simpa [Real.rpow_def_of_pos (Gamma_pos_of_pos hs),mul_comm] using h

/-- A single bound controls both tails of every logarithmic approximation,
uniformly in the truncation length. -/
theorem fractionalEuler_log_abs_exponential_bound {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ B : ℝ, ∀ n : ℕ,
      Integrable (fun w => exp (δ*|log (fractionalEulerScale r n w)|)) (fractionalEulerLaw r n) ∧
      (∫ w, exp (δ*|log (fractionalEulerScale r n w)|) ∂fractionalEulerLaw r n) ≤ B := by
  let V := fun (s : ℝ) (n : ℕ) => ∫ w, (fractionalEulerScale r n w)^(s-1) ∂fractionalEulerLaw r n
  have bound (s : ℝ) (hs : 0 < s) : BddAbove (range (V s)) :=
    (fractionalEulerScale_moments_tendsto hr hs).bddAbove_range
  obtain ⟨b,hb⟩ := bound (1+δ) (by linarith)
  obtain ⟨c,hc⟩ := bound (1-δ) (by linarith)
  refine ⟨b+c,?_⟩
  intro n
  let Y := fractionalEulerScale r n
  let μ := fractionalEulerLaw r n
  have hi (s : ℝ) (hs : 0 < s) : Integrable (fun w => (Y w)^(s-1)) μ :=
    Integrable.of_integral_ne_zero ((fractionalEulerScale_moment hr hs n).trans_ne (exp_pos _).ne')
  let g := fun w => (Y w)^((1+δ)-1)+(Y w)^((1-δ)-1)
  have hg : Integrable g μ := (hi _ (by linarith)).add (hi _ (by linarith))
  have H (w) : exp (δ*|log (Y w)|) ≤ g w := by
    have hp : 0 < Y w := exp_pos _
    dsimp only [g]
    rw [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp]
    rcases le_total 0 (log (Y w)) with h|h
    · rw [abs_of_nonneg h,show log (Y w)*((1+δ)-1) = δ*log (Y w) by ring]
      linarith [exp_pos (log (Y w)*((1-δ)-1))]
    · rw [abs_of_nonpos h,show log (Y w)*((1-δ)-1) = δ*(-log (Y w)) by ring]
      linarith [exp_pos (log (Y w)*((1+δ)-1))]
  have hi' : Integrable (fun w => exp (δ*|log (Y w)|)) μ := by
    apply hg.mono'
    · apply Measurable.aestronglyMeasurable
      dsimp [Y,fractionalEulerScale]
      fun_prop
    · exact Eventually.of_forall fun w => by simpa only [Real.norm_of_nonneg (exp_pos _).le] using H w
  refine ⟨hi',(integral_mono hi' hg H).trans ?_⟩
  rw [show (∫ w, g w ∂μ) = V (1+δ) n + V (1-δ) n from integral_add (hi _ (by linarith)) (hi _ (by linarith))]
  exact add_le_add (hb ⟨n,rfl⟩) (hc ⟨n,rfl⟩)

theorem fractionalEuler_log_tail {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ B : ℝ, ∀ (n : ℕ) (R : ℝ),
      (fractionalEulerLaw r n).real {w | R ≤ |log (fractionalEulerScale r n w)|} ≤ B*exp (-(δ*R)) := by
  obtain ⟨B,hB⟩ := fractionalEuler_log_abs_exponential_bound hr hδ hδ'
  refine ⟨B,fun n R => ?_⟩
  have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun w =>
    (exp_pos (δ*|log (fractionalEulerScale r n w)|)).le) (hB n).1 (exp (δ*R))
  simp only [exp_le_exp,mul_le_mul_iff_right₀ hδ] at hm
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact hm.trans (hB n).2

end
end FujiiPaper
