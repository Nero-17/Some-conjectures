import Q494.LocalParamLimit
import Q494.SunInvH

namespace Q494.Modular
open Filter Topology Function Q494.Eta Q494.Eta.XCert

theorem inert50_inv_eq (z : ℂ) :
    sunInvH z = actualX z / sunTheta sunU z := rfl

theorem inert50_inv_limit {ι : Type*} {l : Filter ι} (z : ι → ℂ)
    (hz : Tendsto (fun i => Periodic.qParam 1 (z i)) l (𝓝 0)) :
    Tendsto (fun i => Periodic.qParam 1 (z i) * sunInvH (z i)) l (𝓝 1) := by
  have h := (sunX_limit z hz).div (sunTheta_limit z hz) one_ne_zero
  rw [div_one] at h
  simp only [inert50_inv_eq, ← mul_div_assoc]
  exact h

end Q494.Modular
