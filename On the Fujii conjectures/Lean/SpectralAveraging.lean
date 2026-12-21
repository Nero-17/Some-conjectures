import SpectralMaximum

open Set Filter Complex MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

theorem betaPhaseOrbit_add (x y : ℝ) :
    betaPhaseOrbit (x+y) = betaPhaseOrbit x * betaPhaseOrbit y := by
  funext ρ
  simp [betaPhaseOrbit,mul_add,Circle.exp_add]

private theorem phase_mellin_moment (kernel : MellinFamily) (a q : ℝ) (ρ : CriticalBetaZero) :
    let W := fun t : ℝ => kernel.K a q t * t^((1/2:ℝ)-1)
    (∫ t in Ioi (0:ℝ), (W t:ℂ) * ((betaPhaseOrbit (Real.log t) ρ:Circle):ℂ)) =
      mellin (fun t => (kernel.K a q t:ℂ)) ρ.val := by
  intro W
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change (W t:ℂ) * Complex.exp (((ρ.val.im*Real.log t:ℝ):ℂ)*I) =
    (t:ℂ)^(ρ.val-1)*(kernel.K a q t:ℂ)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_log ht.le]
  dsimp only [W]
  rw [Real.rpow_def_of_pos ht]
  push_cast
  rw [mul_assoc, ← Complex.exp_add, mul_comm (kernel.K a q t:ℂ)]
  congr 2
  conv_rhs => rw [← Complex.re_add_im ρ.val,ρ.property.1]
  push_cast
  ring

/-- Increasing order is positive averaging along translates of the actual
phase orbit. The weighting measure has the real Mellin mass at 1/2. -/
theorem betaTorusProfile_add_order (kernel : MellinFamily) {a r q : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq : 0 < q) (z : CriticalBetaZero → Circle) :
    let W := fun t : ℝ => kernel.K a q t * t^((1/2:ℝ)-1)
    IntegrableOn (fun t => W t * betaTorusProfile kernel a r (z * betaPhaseOrbit (Real.log t))) (Ioi 0) ∧
    betaTorusProfile kernel a (r+q) z =
      ∫ t in Ioi (0:ℝ), W t * betaTorusProfile kernel a r (z * betaPhaseOrbit (Real.log t)) := by
  intro W
  haveI : Countable {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} := by
    have h := beta_zero_height_summable.countable_support
    have hpos (ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}) : 0 < (betaMultiplicity ρ.val : ℝ)/(2+|ρ.val.im|)^3 := by
      have hn := (betaMultiplicity_pos_iff ρ.val).mpr ρ.property.2
      positivity
    have hu : Function.support (fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} => (betaMultiplicity ρ.val : ℝ)/(2+|ρ.val.im|)^3) = univ :=
      eq_univ_of_forall (fun ρ => (hpos ρ).ne')
    rw [hu] at h
    exact countable_univ_iff.mp h
  let μ := volume.restrict (Ioi (0:ℝ))
  let M := fun r => mellin (fun t => (kernel.K a r t:ℂ))
  let c := fun ρ : CriticalBetaZero => (betaMultiplicity ρ.val:ℂ)*M r ρ.val*(z ρ:ℂ)
  have hw : Integrable W μ := (kernel.moments a q (1/2) ha hq (by norm_num)).1
  have hpos : ∀ᵐ t ∂μ, 0 ≤ W t := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono
    fun t ht => mul_nonneg (kernel.positive _ _ _ ha hq ht).le (Real.rpow_nonneg ht.le _)
  have hc : Summable (fun ρ => ‖c ρ‖) := by
    simpa only [c,norm_mul,Circle.norm_coe,mul_one] using
      (beta_profile_coefficients_summable kernel ha hr)
  let f := fun (ρ : CriticalBetaZero) (t : ℝ) =>
    c ρ * ((W t:ℂ) * ((betaPhaseOrbit (Real.log t) ρ:Circle):ℂ))
  have hn (ρ : CriticalBetaZero) (t : ℝ) : ‖f ρ t‖ = ‖c ρ‖*‖W t‖ := by
    simp only [f,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real]
  have hmeas (ρ : CriticalBetaZero) :
      AEStronglyMeasurable (fun t : ℝ => ((betaPhaseOrbit (Real.log t) ρ:Circle):ℂ)) μ := by
    dsimp [betaPhaseOrbit,Circle.coe_exp]
    fun_prop
  have hi (ρ : CriticalBetaZero) : Integrable (f ρ) μ := by
    apply (hw.norm.const_mul ‖c ρ‖).mono'
    · exact (hw.ofReal.aestronglyMeasurable.mul (hmeas ρ)).const_mul _
    · exact Eventually.of_forall fun t => (hn ρ t).le
  have hnorm : Summable (fun ρ => ∫ t, ‖f ρ t‖ ∂μ) := by
    simpa only [hn,integral_const_mul] using hc.mul_right (∫ t, ‖W t‖ ∂μ)
  have hsum : Integrable (fun t => ∑' ρ, f ρ t) μ := by
    apply (hw.norm.const_mul (∑' ρ, ‖c ρ‖)).mono'
    · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset CriticalBetaZero))
          (f := fun s t => ∑ ρ ∈ s, f ρ t)
      · intro s
        exact (integrable_finset_sum s (fun ρ _ => hi ρ)).1
      · apply Eventually.of_forall
        intro t
        have hs : Summable (fun ρ => ‖f ρ t‖) := by
          simpa only [hn] using hc.mul_right ‖W t‖
        exact hs.of_norm.hasSum
    · apply Eventually.of_forall
      intro t
      have hs : Summable (fun ρ => ‖f ρ t‖) := by
        simpa only [hn] using hc.mul_right ‖W t‖
      exact (norm_tsum_le_tsum_norm hs).trans_eq (by simp only [hn,tsum_mul_right])
  have hconst := hw.ofReal.mul_const (M r (1/2)/2)
  let G := fun t => (W t:ℂ)*(M r (1/2)/2) + ∑' ρ, f ρ t
  have hG : Integrable G μ := hconst.add hsum
  have hval (t : ℝ) : W t * betaTorusProfile kernel a r (z * betaPhaseOrbit (Real.log t)) = -(G t).re := by
    have he : (W t:ℂ) * (M r (1/2)/2 +
        ∑' ρ : CriticalBetaZero, (betaMultiplicity ρ.val:ℂ)*M r ρ.val*
          (((z * betaPhaseOrbit (Real.log t)) ρ:Circle):ℂ)) = G t := by
      dsimp only [G]
      rw [mul_add,← tsum_mul_left]
      congr 1
      apply tsum_congr
      intro ρ
      simp only [f,c,Pi.mul_apply,Circle.coe_mul]
      ring
    rw [← he]
    simp [betaTorusProfile,M,Complex.mul_re] <;> ring
  have hmass : (∫ t, (W t:ℂ) ∂μ) = M q (1/2) := by
    obtain ⟨F,_,hf,he⟩ := kernel_mellin_analytic kernel ha hq
    have h := (he ((1/2:ℝ):ℂ) (by norm_num)).symm.trans (hf (1/2) (by norm_num))
    refine (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := W)).trans ?_
    exact (congrArg Complex.ofReal (kernel.moments a q (1/2) ha hq (by norm_num)).2).trans (by simpa [M] using h.symm)
  have hv : (∫ t, G t ∂μ) = M (r+q) (1/2)/2 +
      ∑' ρ : CriticalBetaZero, (betaMultiplicity ρ.val:ℂ)*M (r+q) ρ.val*(z ρ:ℂ) := by
    refine (integral_add hconst hsum).trans ?_
    rw [integral_mul_const]
    change (∫ t, (W t:ℂ) ∂μ) * _ + _ = _
    rw [hmass,
      ← integral_tsum_of_summable_integral_norm hi hnorm]
    congr 1
    · dsimp only [M]
      rw [kernel_mellin_add_order kernel ha hr hq (by norm_num)]
      ring
    · apply tsum_congr
      intro ρ
      simp only [f,integral_const_mul]
      rw [show (∫ t, (W t:ℂ)*((betaPhaseOrbit (Real.log t) ρ:Circle):ℂ) ∂μ) =
        M q ρ.val from phase_mellin_moment kernel a q ρ]
      dsimp only [c,M]
      rw [kernel_mellin_add_order kernel ha hr hq (by rw [ρ.property.1]; norm_num)]
      ring
  constructor
  · exact hG.re.neg.congr (Eventually.of_forall fun t => (hval t).symm)
  · change _ = ∫ t, _ ∂μ
    simp_rw [hval]
    rw [integral_neg]
    change _ = -(∫ t, @RCLike.re ℂ _ (G t) ∂μ)
    rw [integral_re hG,hv]
    rfl

end
end FujiiPaper
