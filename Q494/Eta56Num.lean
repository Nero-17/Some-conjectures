import Q494.LocalParamEulerBound
import Q494.Theta24ExprBase
import Q494.EtaIntegralX

namespace Q494.Modular
open Filter Topology Function Q494.Eta.XCert

theorem eta56_num_mem
    (hq : Tendsto (Periodic.qParam 1) (comap Complex.im atTop) (𝓝 0)) :
    (fun z => theta24A (Periodic.qParam 1 z), PowerSeries.map (Int.castRingHom ℂ) etaA) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1) := by
  have hn (z : ℂ) : Periodic.qParam 1 z ≠ 0 := Complex.exp_ne_zero _
  let R := ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1)
  have hp := R.mul_mem (euler_mem hq hn 1 (by decide)) (euler_mem hq hn 2 (by decide))
  rw [etaA, map_pow, map_mul]
  exact R.pow_mem hp 2

end Q494.Modular
