import Q494.ModularPrincipalActual
import Q494.Theta24Inv
import Q494.Theta24Limit
import Q494.SunOrderAux

open Filter Topology UpperHalfPlane

namespace Q494.Modular

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem theta24_identity {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) (z : ℂ) (hz : 0 < z.im) :
    sunTheta sunU z ^ 24 = Eta.xOfU (sunU z) ^ 18 * theta24Delta z := by
  let f : ℍ → ℂ := fun w => theta24Ratio w - Eta.xOfU (sunU w)^18
  have hm : f ∈ modularPlus principalGroup :=
    (modularPlus principalGroup).sub_mem (theta24Ratio_mem h)
      ((modularPlus principalGroup).pow_mem (principal_actual_mem h) 18)
  have ht : Tendsto f atImInfty (𝓝 0) := theta24_ratio_limit
  have hb : Asymptotics.IsBigO atImInfty f (fun _ => (1 : ℂ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp ht 1 zero_lt_one] with w hw
    simpa only [dist_zero_right, norm_one, one_mul] using hw.le
  let w : ℍ := ⟨z,hz⟩
  have hc : (fun _ : ℍ => f w) = f := funext (principal_group_constant f hm hb w)
  have ht' : Tendsto f atImInfty (𝓝 (f w)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℍ => f w) atImInfty (𝓝 (f w))).congr'
      (Filter.Eventually.of_forall (congrFun hc))
  have he : f w = 0 := tendsto_nhds_unique ht' ht
  exact (div_eq_iff (sun_delta_regular hz).2).mp (sub_eq_zero.mp he)

end Q494.Modular
