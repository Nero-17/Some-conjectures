import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Positive convolution for the integer-order slice. We use the paper's
large scale X, so F(t) below denotes the negative of the race at scale t. -/
open Filter Set MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

def laplaceStep (F : ℝ → ℝ) (X : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(t / X)) * F t / t

/-- A compact interval in the positive half-line gives a quantitative lower
bound. The remaining integration region has a nonnegative contribution. -/
theorem laplaceStep_lower {F : ℝ → ℝ} {X T B : ℝ}
    (hX : 0 < X) (hT : 0 < T) (hTB : T ≤ B)
    (hF : ∀ t, 0 < t → 0 ≤ F t) (htail : ∀ t, T ≤ t → 1 ≤ F t)
    (hint : IntegrableOn (fun t => Real.exp (-(t / X)) * F t / t) (Ioi 0)) :
    Real.exp (-(B / X)) * Real.log (B / T) ≤ laplaceStep F X := by
  have hsub : Ioc T B ⊆ Ioi (0 : ℝ) := fun _ ht => hT.trans ht.1
  have hlow : IntegrableOn (fun t : ℝ => Real.exp (-(B/X)) * t⁻¹) (Ioc T B) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (hT.trans_le ht.1).ne'))
  calc
    _ = ∫ t in Ioc T B, Real.exp (-(B/X)) * t⁻¹ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hTB, integral_inv_of_pos hT (hT.trans_le hTB)]
    _ ≤ ∫ t in Ioc T B, Real.exp (-(t/X)) * F t / t := by
      apply setIntegral_mono_on hlow (hint.mono_set hsub) measurableSet_Ioc
      intro t ht
      rw [← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ (hT.trans ht.1).le
      calc
        Real.exp (-(B/X)) ≤ Real.exp (-(t/X)) :=
          Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ht.2 hX.le))
        _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le (htail t ht.1.le)
    _ ≤ laplaceStep F X := by
      apply setIntegral_mono_set hint _ (Filter.Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hF t ht)) ht.le

/-- The positivity and divergence assertions propagate through the integral,
including at finite X. -/
theorem laplaceStep_propagates {F : ℝ → ℝ} (hF : ∀ t, 0 < t → 0 ≤ F t)
    (hlim : Tendsto F atTop atTop)
    (hint : ∀ X : ℝ, 0 < X →
      IntegrableOn (fun t => Real.exp (-(t/X)) * F t / t) (Ioi 0)) :
    (∀ X, 0 < X → 0 < laplaceStep F X) ∧ Tendsto (laplaceStep F) atTop atTop := by
  obtain ⟨b, hb⟩ := (tendsto_atTop_atTop.mp hlim) 1
  let T := max b 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht : ∀ t, T ≤ t → 1 ≤ F t := fun t h => hb t ((le_max_left _ _).trans h)
  constructor
  · intro X hX
    apply lt_of_lt_of_le _ (laplaceStep_lower hX hT (le_add_of_nonneg_right zero_le_one) hF ht (hint X hX))
    exact mul_pos (Real.exp_pos _) (Real.log_pos ((one_lt_div hT).2 (by linarith)))
  · have grow : Tendsto (fun X : ℝ => Real.exp (-1) * Real.log (X/T)) atTop atTop :=
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hT)).const_mul_atTop (Real.exp_pos _)
    apply tendsto_atTop_mono' _ _ grow
    filter_upwards [eventually_ge_atTop T] with X hTX
    have hX := hT.trans_le hTX
    simpa [div_self hX.ne'] using laplaceStep_lower hX hT hTX hF ht (hint X hX)

/-- The two sign assertions at every positive integer order follow from the
base case and the absolutely convergent recurrence of the manuscript. -/
theorem integer_signs_of_recurrence (F : ℕ → ℝ → ℝ)
    (hbase : (∀ X, 0 < X → 0 < F 1 X) ∧ Tendsto (F 1) atTop atTop)
    (hrec : ∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, 0 < X → F (k+1) X = laplaceStep (F k) X)
    (hint : ∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, 0 < X →
      IntegrableOn (fun t => Real.exp (-(t/X)) * F k t / t) (Ioi 0)) :
    ∀ k : ℕ, 1 ≤ k → (∀ X, 0 < X → 0 < F k X) ∧ Tendsto (F k) atTop atTop := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    obtain ⟨hpos, hlim⟩ := laplaceStep_propagates (fun X hX => (ih.1 X hX).le) ih.2 (hint k hk)
    constructor
    · exact fun X hX => (hrec k hk X hX).symm ▸ hpos X hX
    · apply hlim.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using (hrec k hk X hX).symm

/-- In the revised proof the input can change sign on a bounded interval.
Its negative contribution is controlled by the absolutely convergent
integral at X=1. Divergence alone propagates through a convolution. -/
theorem laplaceStep_diverges_of_diverges {F : ℝ → ℝ} (hlim : Tendsto F atTop atTop)
    (hint : ∀ X : ℝ, 0 < X →
      IntegrableOn (fun t => Real.exp (-(t/X)) * F t / t) (Ioi 0)) :
    Tendsto (laplaceStep F) atTop atTop := by
  obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp hlim) 0
  let pos (t : ℝ) := max (F t) 0
  have posInt (X : ℝ) (hx : 0 < X) :
      IntegrableOn (fun t => Real.exp (-(t/X)) * pos t / t) (Ioi 0) := by
    apply (hint X hx).pos_part.congr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    have hweight : 0 ≤ Real.exp (-(t/X))/t := div_nonneg (Real.exp_pos _).le ht.le
    change max (Real.exp (-(t/X))*F t/t) 0 = Real.exp (-(t/X))*max (F t) 0/t
    rw [show Real.exp (-(t/X))*F t/t = (Real.exp (-(t/X))/t)*F t by ring,
        show Real.exp (-(t/X))*max (F t) 0/t = (Real.exp (-(t/X))/t)*max (F t) 0 by ring,
        mul_max_of_nonneg _ _ hweight, mul_zero]
  have poslim := (laplaceStep_propagates (F := pos) (fun t _ => le_max_right _ _)
    (tendsto_atTop_mono (fun t => le_max_left _ _) hlim) posInt).2
  let error (t : ℝ) := Real.exp T * |Real.exp (-t) * F t / t|
  have ei : IntegrableOn error (Ioi 0) := by
    simpa [error] using ((hint 1 zero_lt_one).abs.const_mul (Real.exp T))
  apply tendsto_atTop_mono' _ _ (tendsto_atTop_add_const_right atTop (-(∫ t in Ioi 0, error t)) poslim)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  change laplaceStep pos X - (∫ t in Ioi 0, error t) ≤ laplaceStep F X
  apply sub_le_iff_le_add.mpr
  unfold laplaceStep
  rw [← integral_add (hint X hX) ei]
  apply setIntegral_mono_on (posInt X hX) ((hint X hX).add ei) measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  change Real.exp (-(t/X))*max (F t) 0/t ≤ Real.exp (-(t/X))*F t/t + error t
  by_cases hFt : 0 ≤ F t
  · rw [max_eq_left hFt]
    exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  · have htT : t < T := lt_of_not_ge (fun h => hFt (hT t h))
    have h1 : Real.exp (-(t/X)) ≤ Real.exp T * Real.exp (-t) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [div_pos ht' hX]
    have hneg : Real.exp (-t) * F t / t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (le_of_not_ge hFt)) ht'.le
    simp only [max_eq_right (le_of_not_ge hFt), mul_zero, zero_div, error, abs_of_nonpos hneg]
    have hmul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_right h1 (le_of_not_ge hFt)) ht'.le
    linarith only [show Real.exp T * (Real.exp (-t)*F t/t) ≤ Real.exp (-(t/X))*F t/t by
      convert hmul using 1
      ring]

/-- A probability average over positive dilations preserves divergence to
minus infinity when the averaged function is bounded above. -/
theorem dilation_average_atBot {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F D : ℝ → ℝ} {scale : Ω → ℝ} {B : ℝ}
    (hlim : Tendsto F atTop atBot) (hbound : ∀ t > 0, F t ≤ B)
    (hscale : ∀ᵐ w ∂μ, 0 < scale w)
    (hi : ∀ X > 0, Integrable (fun w => F (X * scale w)) μ)
    (havg : ∀ X > 0, D X = ∫ w, F (X * scale w) ∂μ) : Tendsto D atTop atBot := by
  apply tendsto_atBot.mpr
  intro b
  let c := b-1
  let clip := fun (X : ℝ) (w : Ω) => max c (F (X * scale w))
  have hc : Tendsto (fun X => ∫ w, clip X w ∂μ) atTop (𝓝 c) := by
    suffices Tendsto (fun X => ∫ w, clip X w ∂μ) atTop (𝓝 (∫ _ : Ω, c ∂μ)) by simpa
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => |c| + |B|)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
      exact ((integrable_const c).sup (hi X hX)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
      filter_upwards [hscale] with w hw
      change |max c (F (X * scale w))| ≤ _
      rw [abs_le]
      constructor
      · exact le_trans (by linarith [neg_abs_le c, abs_nonneg B]) (le_max_left _ _)
      · exact max_le (by linarith [le_abs_self c, abs_nonneg B])
          ((hbound _ (mul_pos hX hw)).trans (by linarith [le_abs_self B, abs_nonneg c]))
    · exact integrable_const _
    · filter_upwards [hscale] with w hw
      have ht := (hlim.comp (tendsto_id.atTop_mul_const hw)).eventually (eventually_le_atBot c)
      apply tendsto_const_nhds.congr'
      filter_upwards [ht] with X hX using (max_eq_left hX).symm
  filter_upwards [eventually_gt_atTop (0:ℝ), hc.eventually (gt_mem_nhds (show c < b by dsimp [c]; linarith))] with X hX hclip
  rw [havg X hX]
  exact (integral_mono (hi X hX) ((integrable_const c).sup (hi X hX))
    (fun w => le_max_right _ _)).trans hclip.le

end
end FujiiPaper
