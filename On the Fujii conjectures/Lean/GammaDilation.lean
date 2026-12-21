import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import MellinUniqueness
import Mathlib.Tactic

open Real Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace FujiiPaper

/-- Gauss multiplication with the constant removed by evaluation at one.
This gives the Mellin moments of the dilation from an integer exponent to one. -/
theorem logGamma_multiplication_normalized (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    log (Gamma x) = (x-1) * log n +
      ∑ j ∈ Finset.range n, (log (Gamma ((x+j)/n)) - log (Gamma ((1+(j:ℝ))/n))) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let f (y : ℝ) := y * log n + ∑ j ∈ Finset.range n, log (Gamma ((y+j)/n))
  have hc : ConvexOn ℝ (Ioi 0) f := by
    refine ⟨convex_Ioi _, ?_⟩
    intro y hy z hz u v hu hv huv
    have hj (j : ℕ) : log (Gamma ((u*y+v*z+j)/n)) ≤
        u * log (Gamma ((y+j)/n)) + v * log (Gamma ((z+j)/n)) := by
      have hy' : 0 < (y+j)/n := div_pos (add_pos_of_pos_of_nonneg hy (Nat.cast_nonneg j)) hn'
      have hz' : 0 < (z+j)/n := div_pos (add_pos_of_pos_of_nonneg hz (Nat.cast_nonneg j)) hn'
      have h := convexOn_log_Gamma.2 hy' hz' hu hv huv
      simp only [Function.comp_apply, smul_eq_mul] at h
      rw [show (u*y+v*z+j)/n = u*((y+j)/n)+v*((z+j)/n) by
        linear_combination -(j:ℝ)/(n:ℝ) * huv]
      exact h
    dsimp [f]
    simp only [smul_eq_mul, mul_add, Finset.mul_sum]
    have h := Finset.sum_le_sum (s := Finset.range n) (fun j _ => hj j)
    rw [Finset.sum_add_distrib] at h
    linarith [show (u*y+v*z)*log n = u*(y*log n) + v*(z*log n) by ring]
  have hrec {y : ℝ} (hy : 0 < y) : f (y+1) = f y + log y := by
    let g (j : ℕ) := log (Gamma ((y+j)/n))
    have shift : (∑ j ∈ Finset.range n, g (j+1)) + g 0 =
        (∑ j ∈ Finset.range n, g j) + g n :=
      (Finset.sum_range_succ' g n).symm.trans (Finset.sum_range_succ g n)
    have hend : g n = g 0 + log y - log n := by
      dsimp [g]
      rw [show (y+(n:ℝ))/n = y/n+1 by field_simp, Gamma_add_one (div_pos hy hn').ne',
        log_mul (div_pos hy hn').ne' (Gamma_pos_of_pos (div_pos hy hn')).ne', log_div hy.ne' hn'.ne']
      simp; ring
    have hterm (j : ℕ) : log (Gamma ((y+1+j)/n)) = g (j+1) := by
      dsimp [g]; push_cast; ring_nf
    simp only [f, hterm]
    change (y+1)*log n + _ = y*log n + (∑ j ∈ Finset.range n, g j) + log y
    linarith [show (y+1)*log n = y*log n + log n by ring]
  have h := tendsto_nhds_unique (BohrMollerup.tendsto_log_gamma hx)
    (BohrMollerup.tendsto_logGammaSeq hc hrec hx)
  rw [h, Finset.sum_sub_distrib]
  dsimp [f]
  ring

theorem gamma_multiplication_normalized (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    Gamma x = (n:ℝ)^(x-1) *
      ∏ j ∈ Finset.range n, (Gamma ((x+j)/n) / Gamma ((1+(j:ℝ))/n)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← exp_log (Gamma_pos_of_pos hx), logGamma_multiplication_normalized n hn hx,
    exp_add, exp_sum, Real.rpow_def_of_pos hn']
  congr 1
  · rw [mul_comm]
  · apply Finset.prod_congr rfl
    intro j hj
    rw [exp_sub, exp_log (Gamma_pos_of_pos (div_pos (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg j)) hn')),
      exp_log (Gamma_pos_of_pos (div_pos (by positivity) hn'))]

theorem gamma_unit_rate_moment {a q : ℝ} (ha : 0 < a) (hq : 0 < a+q) :
    (∫ t : ℝ, t^q ∂gammaMeasure a 1) = Gamma (a+q) / Gamma a := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul₀]
  · have he (t : ℝ) : (gammaPDF a 1 t).toReal • t^q =
        (Ici (0:ℝ)).indicator (fun t : ℝ => (1/Gamma a) * (t^(a-1) * exp (-t) * t^q)) t := by
      by_cases ht : 0 ≤ t
      · rw [indicator_of_mem (show t ∈ Ici (0:ℝ) from ht), gammaPDF_of_nonneg ht,
          ENNReal.toReal_ofReal (by positivity)]
        simp [smul_eq_mul]; ring
      · simp [Set.indicator, Set.mem_Ici, ht, gammaPDF_of_neg (lt_of_not_ge ht)]
    simp_rw [he]
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
    have hh : (∫ t in Ioi (0:ℝ), t^(a-1) * exp (-t) * t^q) = Gamma (a+q) := by
      rw [Gamma_eq_integral hq]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [show a+q-1 = a-1+q by ring, Real.rpow_add (show 0 < t from ht)]
      ring
    rw [hh]; ring
  · exact (measurable_gammaPDFReal a 1).ennreal_ofReal.aemeasurable
  · exact .of_forall (fun _ => ENNReal.ofReal_lt_top)

theorem gamma_unit_rate_positive (a : ℝ) : ∀ᵐ t ∂gammaMeasure a 1, 0 < t := by
  unfold gammaMeasure
  apply (ae_withDensity_iff ((measurable_gammaPDFReal a 1).ennreal_ofReal)).2
  have hzero : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [hzero] with t ht
  intro hn
  exact lt_of_not_ge (fun h => hn (gammaPDF_of_neg (lt_of_le_of_ne h ht)))

/-- Remove the last factor (shape one) from Gauss multiplication. The
remaining factors are precisely the moments of the required random dilation. -/
theorem dilation_gamma_product (m : ℕ) {s : ℝ} (hs : -1 < s) :
    ((m:ℝ)+1)^s * (∏ j ∈ Finset.range m,
      Gamma ((s+1+j)/((m:ℝ)+1)) / Gamma ((1+(j:ℝ))/((m:ℝ)+1))) =
      Gamma (s+1) / Gamma (1+s/((m:ℝ)+1)) := by
  have hn : 0 < (m:ℝ)+1 := by positivity
  have hx : 0 < s+1 := by linarith
  have hl : (s+1+m)/((m:ℝ)+1) = 1+s/((m:ℝ)+1) := by field_simp; ring
  have hg := gamma_multiplication_normalized (m+1) (Nat.zero_lt_succ _) hx
  rw [Finset.prod_range_succ] at hg
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, hl,
    show (1+(m:ℝ))/((m:ℝ)+1) = 1 by rw [add_comm, div_self hn.ne'], Gamma_one, div_one] at hg
  apply (eq_div_iff ?_).2
  · rw [hg]; ring
  · apply (Gamma_pos_of_pos _).ne'
    rw [← hl]
    exact div_pos (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg m)) hn

/-- Independent unit-rate Gamma coordinates of shapes 1/(m+1), ..., m/(m+1). -/
noncomputable def gammaDilationLaw (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun j : Fin m => gammaMeasure ((1+(j.val:ℝ))/((m:ℝ)+1)) 1)

private instance gammaCoordinateProbability (m : ℕ) (j : Fin m) :
    IsProbabilityMeasure (gammaMeasure ((1+(j.val:ℝ))/((m:ℝ)+1)) 1) :=
  isProbabilityMeasureGamma (by positivity) zero_lt_one

instance gammaDilationProbability (m : ℕ) : IsProbabilityMeasure (gammaDilationLaw m) := by
  unfold gammaDilationLaw
  infer_instance

noncomputable def gammaDilationScale (m : ℕ) (w : Fin m → ℝ) : ℝ :=
  ((m:ℝ)+1) * exp ((∑ j, log (w j))/((m:ℝ)+1))

theorem gammaDilationScale_pos (m : ℕ) (w : Fin m → ℝ) : 0 < gammaDilationScale m w := by
  unfold gammaDilationScale
  positivity

theorem gammaDilationScale_moment (m : ℕ) {s : ℝ} (hs : -1 < s) :
    (∫ w, (gammaDilationScale m w)^s ∂gammaDilationLaw m) =
      Gamma (s+1) / Gamma (1+s/((m:ℝ)+1)) := by
  let n : ℝ := (m:ℝ)+1
  have hn : 0 < n := by dsimp [n]; positivity
  have hp : ∀ᵐ w ∂gammaDilationLaw m, ∀ j, 0 < w j := by
    apply ae_all_iff.mpr
    intro j
    apply Measure.tendsto_eval_ae_ae.eventually
    exact gamma_unit_rate_positive _
  have he : (fun w => (gammaDilationScale m w)^s) =ᵐ[gammaDilationLaw m]
      (fun w => n^s * ∏ j, (w j)^(s/n)) := by
    filter_upwards [hp] with w hw
    change (n * exp ((∑ j, log (w j))/n))^s = _
    rw [Real.mul_rpow hn.le (exp_pos _).le, ← exp_mul, div_mul_eq_mul_div,
      mul_div_assoc, Finset.sum_mul, exp_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [Real.rpow_def_of_pos (hw j)]
  rw [integral_congr_ae he, integral_const_mul]
  change n^s * (∫ w : Fin m → ℝ, ∏ j, (w j)^(s/n) ∂Measure.pi
    (fun j : Fin m => gammaMeasure ((1+(j.val:ℝ))/n) 1)) = _
  let spaces (j : Fin m) : MeasureSpace ℝ :=
    ⟨gammaMeasure ((1+(j.val:ℝ))/n) 1⟩
  have sig (j : Fin m) : SigmaFinite (spaces j).volume := by
    change SigmaFinite (gammaMeasure ((1+(j.val:ℝ))/((m:ℝ)+1)) 1)
    infer_instance
  have hint : (∫ w : Fin m → ℝ, ∏ j, (w j)^(s/n) ∂Measure.pi
      (fun j : Fin m => gammaMeasure ((1+(j.val:ℝ))/n) 1)) =
      ∏ j : Fin m, ∫ t : ℝ, t^(s/n) ∂gammaMeasure ((1+(j.val:ℝ))/n) 1 :=
    @integral_fin_nat_prod_eq_prod ℝ _ m (fun _ => ℝ) _ (fun j => (spaces j).volume) sig (fun _ (x : ℝ) => x^(s/n))
  rw [hint]
  have hm (j : Fin m) : (∫ t : ℝ, t^(s/n) ∂gammaMeasure ((1+(j.val:ℝ))/n) 1) =
      Gamma ((s+1+j.val)/n) / Gamma ((1+(j.val:ℝ))/n) := by
    have hsum : (1+(j.val:ℝ))/n + s/n = (s+1+j.val)/n := by ring
    have hq : 0 < (1+(j.val:ℝ))/n + s/n := by
      rw [hsum]
      exact div_pos (add_pos_of_pos_of_nonneg (by linarith) (Nat.cast_nonneg _)) hn
    rw [gamma_unit_rate_moment (div_pos (by positivity) hn) hq, hsum]
  simp_rw [hm]
  rw [Finset.prod_fin_eq_prod_range]
  rw [← dilation_gamma_product m hs]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [Finset.mem_range.mp hj, n]

@[fun_prop] private theorem gamma_scale_measurable (m : ℕ) : Measurable (gammaDilationScale m) := by
  unfold gammaDilationScale
  fun_prop

theorem scaled_exponential_moment {n u s : ℝ}
    (hn : 0 < n) (hu : 0 < u) (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), exp (-((t/u)^n)) * t^(s-1)) = u^s * (Gamma (s/n)/n) := by
  let f := fun t : ℝ => exp (-((t/u)^n)) * t^(s-1)
  have hchange : (∫ t in Ioi (0:ℝ), u * f (u*t)) = ∫ t in Ioi (0:ℝ), f t := by
    rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 hu]
    simp [smul_eq_mul, ← mul_assoc, hu.ne']
  change (∫ t in Ioi (0:ℝ), f t) = _
  rw [← hchange]
  calc
    _ = ∫ t in Ioi (0:ℝ), u^s * (t^(s-1) * exp (-(t^n))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp [f]
      rw [mul_div_cancel_left₀ _ hu.ne', mul_rpow hu.le (show 0 ≤ t from le_of_lt ht)]
      have hu' : u^(s-1)*u = u^s := by rw [← rpow_add_one hu.ne']; simp
      rw [← hu']
      ring
    _ = _ := by
      rw [integral_const_mul, integral_rpow_mul_exp_neg_rpow hn (by linarith : -1 < s-1)]
      simp [div_eq_mul_inv, mul_comm]

/-- The Mellin transform of the averaged weight agrees with that of the
exponential at every positive real argument. -/
theorem gamma_dilation_mellin (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), (∫ w, exp (-((t/gammaDilationScale m w)^((m:ℝ)+1)))
      ∂gammaDilationLaw m) * t^(s-1)) = Gamma s := by
  let n : ℝ := (m:ℝ)+1
  have hn : 0 < n := by dsimp [n]; positivity
  let f := fun (w : Fin m → ℝ) (t : ℝ) => exp (-((t/gammaDilationScale m w)^n)) * t^(s-1)
  have hm (w) : (∫ t in Ioi (0:ℝ), f w t) = (gammaDilationScale m w)^s * (Gamma (s/n)/n) :=
    scaled_exponential_moment hn (gammaDilationScale_pos m w) hs
  have hga := gammaDilationScale_moment m (show -1 < s by linarith)
  have hgs : 0 < Gamma (s+1) / Gamma (1+s/n) := div_pos (Gamma_pos_of_pos (by linarith))
    (Gamma_pos_of_pos (by positivity))
  have hint : Integrable (fun w => (gammaDilationScale m w)^s) (gammaDilationLaw m) :=
    Integrable.of_integral_ne_zero (hga.trans_ne hgs.ne')
  have hf : Integrable (Function.uncurry f) ((gammaDilationLaw m).prod (volume.restrict (Ioi 0))) := by
    have hmeas : Measurable (Function.uncurry f) := by
      dsimp [f, Function.uncurry]
      fun_prop (disch := exact gamma_scale_measurable m)
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
    constructor
    · exact .of_forall (fun w => Integrable.of_integral_ne_zero ((hm w).trans_ne
        (mul_pos (rpow_pos_of_pos (gammaDilationScale_pos m w) _) (div_pos (Gamma_pos_of_pos (div_pos hs hn)) hn)).ne'))
    · apply (hint.mul_const (Gamma (s/n)/n)).congr
      apply Eventually.of_forall
      intro w
      change (gammaDilationScale m w)^s * (Gamma (s/n)/n) = ∫ t in Ioi (0:ℝ), ‖f w t‖
      rw [← hm]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact (Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (rpow_pos_of_pos ht _).le)).symm
  calc
    _ = ∫ t in Ioi (0:ℝ), ∫ w, f w t ∂gammaDilationLaw m := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact (integral_mul_const _ _).symm
    _ = ∫ w, (∫ t in Ioi (0:ℝ), f w t) ∂gammaDilationLaw m := (integral_integral_swap (f := f) hf).symm
    _ = _ := by
      simp_rw [hm]
      rw [integral_mul_const, hga, show 1+s/n = s/n+1 by ring, Gamma_add_one hs.ne',
        Gamma_add_one (div_pos hs hn).ne']
      field_simp [hn.ne', hs.ne', (Gamma_pos_of_pos (div_pos hs hn)).ne']
      <;> ring

/-- For every integer exponent the explicit finite Gamma product provides
the scalar dilation law on the whole positive half-line. -/
theorem gamma_dilation_weight (m : ℕ) {t : ℝ} (ht : 0 < t) :
    exp (-t) = ∫ w, exp (-((t/gammaDilationScale m w)^((m:ℝ)+1))) ∂gammaDilationLaw m := by
  let n : ℝ := (m:ℝ)+1
  have hn : 0 < n := by dsimp [n]; positivity
  let weight := fun (x : ℝ) (w : Fin m → ℝ) => exp (-((x/gammaDilationScale m w)^n))
  have hc : ContinuousOn (fun x => ∫ w, weight x w ∂gammaDilationLaw m) (Ioi 0) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1:ℝ))
    · exact .of_forall (fun z => by
        dsimp [weight]
        apply Measurable.aestronglyMeasurable
        fun_prop (disch := exact gamma_scale_measurable m))
    · filter_upwards [lt_mem_nhds (show 0 < x from hx)] with z hz
      exact .of_forall (fun w => by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (rpow_pos_of_pos (div_pos hz (gammaDilationScale_pos m w)) _).le))
    · exact integrable_const _
    · exact .of_forall (fun w => by
        dsimp [weight]
        apply ContinuousAt.tendsto
        fun_prop (disch := first | positivity | exact hn.le))
  refine positive_density_eq_of_mellin (by fun_prop) hc (fun x _ => (exp_pos _).le)
    (fun x _ => integral_nonneg (fun w => (exp_pos _).le)) ?_ ?_ ht
  · intro s hs
    have h : 0 < s+1 := by linarith
    constructor
    · simpa using GammaIntegral_convergent h
    · apply Integrable.of_integral_ne_zero
      have he := gamma_dilation_mellin m h
      simp only [add_sub_cancel_right] at he
      exact he.trans_ne (Gamma_pos_of_pos h).ne'
  · intro s hs
    have h : 0 < s+1 := by linarith
    simpa using (Gamma_eq_integral h).symm.trans (gamma_dilation_mellin m h).symm

/-- The probability law is explicit, so the transfer of limits uses no
distributional hypotheses. -/
theorem integer_exponent_limit_transfer (kernel : MellinFamily) (m : ℕ)
    (hlim : Tendsto (race kernel ((m:ℝ)+1) 1) atTop atBot) :
    Tendsto (race kernel 1 1) atTop atBot := by
  have hn : 0 < (m:ℝ)+1 := by positivity
  have hw (t : ℝ) (ht : 0 < t) := gamma_dilation_weight m ht
  have hmean (X : ℝ) (hX : 0 < X) := exponential_race_dilation kernel zero_lt_one hn
    (gammaDilationLaw m) (gammaDilationScale m) (.of_forall (gammaDilationScale_pos m))
    (fun t ht => by simpa only [rpow_one] using hw t ht) hX
  obtain ⟨B, hB⟩ := exponential_race_bounded_of_atBot kernel hn hlim
  exact dilation_average_atBot (gammaDilationLaw m) hlim hB (.of_forall (gammaDilationScale_pos m))
    (fun X hX => (hmean X hX).1) (fun X hX => (hmean X hX).2)

theorem failure45_of_arithmetic (kernel : MellinFamily)
    (hlandau : Tendsto (race kernel 1 1) atTop atBot → BetaCriticalLine)
    (hpos : BetaCriticalLine → ∃ᶠ X in atTop, 0 < race kernel 45 1 X) :
    ¬ Tendsto (race kernel 45 1) atTop atBot := by
  intro h
  have h₁ := integer_exponent_limit_transfer kernel 44 (by norm_num; exact h)
  obtain ⟨X, hp, hn⟩ := ((hpos (hlandau h₁)).and_eventually
    (h.eventually (eventually_lt_atBot (0:ℝ)))).exists
  exact (not_lt_of_ge hp.le) hn

end FujiiPaper
