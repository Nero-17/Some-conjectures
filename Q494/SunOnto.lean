import Q494.SunLaws
import Q494.ModularPrincipalGroup
import Q494.ModularPrincipalHolo
import Q494.EtaScaledX
import Q494.SchwarzSurject

namespace Q494.Modular
open UpperHalfPlane Filter Function Q494.Eta
open scoped Topology

theorem sun_norm_tendsto :
    Tendsto (fun z : ℍ => ‖actualX z‖) atImInfty atTop := by
  have hq : Tendsto (fun z : ℍ => Periodic.qParam 1 z) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 1)
  have hs : Tendsto (fun z : ℍ => ‖scaledX (Periodic.qParam 1 z)‖)
      atImInfty (𝓝 1) := by
    simpa only [Function.comp_def, scaledX_zero, norm_one] using
      (scaledX_cont.tendsto.comp hq).norm
  refine tendsto_atTop.2 fun b => ?_
  have hb : Tendsto (fun z : ℍ => ‖Periodic.qParam 1 z‖ * b)
      atImInfty (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hq.norm.mul_const b
  filter_upwards [hb.eventually (Iio_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)),
    hs.eventually (Ioi_mem_nhds (show (1 : ℝ)/2 < 1 by norm_num))] with z hz hw
  change ‖Periodic.qParam 1 z‖ * b < (1 : ℝ)/2 at hz
  change (1 : ℝ)/2 < ‖scaledX (Periodic.qParam 1 z)‖ at hw
  rw [scaledX_eq z z.im_pos, norm_mul] at hw
  exact le_of_lt (lt_of_mul_lt_mul_left (lt_trans hz hw) (norm_nonneg _))

theorem sun_onto {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : Eta.RouseWebb ModularForm.eta ord)
    (a : ℂ) : ∃ z : ℂ, 0 < z.im ∧ Eta.actualX z = a := by
  have hm := principal_group_mem actualX actualX_mdifferentiable
    (fun {d χ} hl {W} hw z hz => sun_actual_invariant h hl hw z hz)
  obtain ⟨z, hz⟩ := schwarz_surject principalGroup ⟨_, hm⟩ principal_group_constant
    sun_norm_tendsto a
  exact ⟨z, z.im_pos, hz⟩

end Q494.Modular

