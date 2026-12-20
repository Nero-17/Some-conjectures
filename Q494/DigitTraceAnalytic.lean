import Q494.ModularPrincipalGroup
import Q494.ModularPrincipalRemovable
import Q494.DigitTracePeriodic

namespace Q494
open UpperHalfPlane Filter Topology Function
open scoped Manifold

theorem digit_principal_analytic (f : ℍ → ℂ) (hf : f ∈ modularPlus principalGroup)
    (n : ℕ) (c : ℂ)
    (hl : Tendsto (fun z : ℍ => (Periodic.qParam 1 (z : ℂ))^n * f z) atImInfty (𝓝 c)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = c ∧
      ∀ᶠ z : ℍ in atImInfty, (Periodic.qParam 1 (z : ℂ))^n * f z =
        F (Periodic.qParam 1 (z : ℂ)) := by
  have hp : Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ) := by
    simpa using digit_principal_periodic f hf
  let H : ℂ → ℂ := fun q => q^n * Periodic.cuspFunction 1 (f ∘ ofComplex) q
  have he (z : ℍ) : H (Periodic.qParam 1 (z : ℂ)) = (Periodic.qParam 1 (z : ℂ))^n * f z := by
    simp [H, hp.eq_cuspFunction one_ne_zero]
  have hd : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (f ∘ ofComplex) z := by
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z hz
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((hf.2 _).comp z (mdifferentiableAt_ofComplex hz))
  have hdH : ∀ᶠ q in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ H q := by
    filter_upwards [hp.eventually_differentiableAt_cuspFunction_nhds_ne_zero
      zero_lt_one hd] with q hq
    exact (differentiableAt_id.pow n).mul hq
  have hi := Periodic.invQParam_tendsto (zero_lt_one : (0 : ℝ) < 1)
  have hH : Tendsto H (𝓝[≠] (0 : ℂ)) (𝓝 c) := by
    apply (hl.comp (tendsto_comap_im_ofComplex.comp hi)).congr'
    filter_upwards [self_mem_nhdsWithin,
      hi.eventually (preimage_mem_comap (Ioi_mem_atTop (0 : ℝ)))] with q hq hpos
    have hz : 0 < (Periodic.invQParam 1 q).im := hpos
    refine (he (ofComplex (Periodic.invQParam 1 q))).symm.trans ?_
    rw [ofComplex_apply_of_im_pos hz]
    exact congrArg H (Periodic.qParam_right_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      (show q ≠ 0 from hq))
  have hb : Asymptotics.IsBigO (𝓝[≠] (0 : ℂ)) H (fun _ => (1 : ℂ)) := by
    apply Asymptotics.IsBigO.of_bound (‖c‖ + 1)
    filter_upwards [hH.norm.eventually (gt_mem_nhds (show ‖c‖ < ‖c‖ + 1 by linarith))]
      with q hq
    simpa only [norm_one, mul_one] using (show ‖H q‖ < ‖c‖ + 1 from hq).le
  obtain ⟨F, ha, hEq⟩ := principal_removable hdH hb
  refine ⟨F, ha, tendsto_nhds_unique
    (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hH.congr' hEq), ?_⟩
  have ht := (Periodic.qParam_tendsto (zero_lt_one : (0 : ℝ) < 1)).comp tendsto_coe_atImInfty
  filter_upwards [ht.eventually hEq] with z hz
  exact (he z).symm.trans hz

end Q494

