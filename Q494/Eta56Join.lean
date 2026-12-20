import Q494.Eta56Return
import Q494.Eta56Theta
import Q494.Eta56Diff
import Q494.Eta56U
import Q494.Eta56Num
import Q494.Eta56Den
import Q494.Curve50Germ

namespace Q494.Modular
open Filter Topology Function PowerSeries Q494.Eta Q494.Eta.XCert
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

theorem eta56_theta_mem {e : PowerSeries ℤ} (a : CuspIntData e) (he : e * etaB = etaA) :
    (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) (subst (X*a.B) a.F)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1) := by
  have hq : Tendsto (Periodic.qParam 1) (comap Complex.im atTop) (𝓝 0) := by
    have hh := inert_q_tendsto.pow 31
    rw [zero_pow (by decide : (31 : ℕ) ≠ 0)] at hh
    exact hh.congr' (Eventually.of_forall fun z => (inertQ_pow31 z).symm)
  have hu := eta56_u_mem he (eta56_num_mem hq) theta24B_germ
  rw [a.hf]
  exact eta56_theta_of_deriv (eta56_return a) hu (eta56_diff_mem hu)

end Q494.Modular
