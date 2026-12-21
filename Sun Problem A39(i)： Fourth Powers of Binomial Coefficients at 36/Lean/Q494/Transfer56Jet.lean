import Q494.Transfer56Regular
import Q494.EtaEulerHolomorphic
import Q494.SchwarzQJet

namespace Q494.Modular
open Function UpperHalfPlane Q494.Eta Filter Topology

theorem transfer56_jet : ∀ᶠ z : ℍ in atImInfty,
    let q := Periodic.qParam 1 (z : ℂ)
    let c := 2 * (Real.pi : ℂ) * Complex.I
    q * deriv actualX (z : ℂ) = c * schwarzShift scaledX q ∧
    q * deriv (deriv actualX) (z : ℂ) = c^2 * schwarzShift (schwarzShift scaledX) q ∧
    q * deriv (deriv (deriv actualX)) (z : ℂ) =
      c^3 * schwarzShift (schwarzShift (schwarzShift scaledX)) q := by
  have ht : Tendsto (fun z : ℍ => Periodic.qParam 1 (z : ℂ)) atImInfty (𝓝 0) := digit_principal_q
  filter_upwards [ht.eventually transfer56_regular_analytic.eventually_analyticAt] with z hz
  let c := 2 * (Real.pi : ℂ) * Complex.I
  refine schwarz_q_jet (Periodic.qParam 1) actualX scaledX (z : ℂ) c
    (Complex.exp_ne_zero _) ?_ hz ?_
  · filter_upwards with u
    have hd : HasDerivAt (Periodic.qParam 1) (c * Periodic.qParam 1 u) u := by
      have hfun : Periodic.qParam 1 = fun w : ℂ => Complex.exp (c*w) := by
        funext w
        simp [Periodic.qParam, c, mul_comm, mul_left_comm, mul_assoc]
      rw [hfun]
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id' u).const_mul c).cexp
    exact ⟨hd.differentiableAt, hd.deriv⟩
  · filter_upwards [Complex.continuous_im.continuousAt.eventually
      (Ioi_mem_nhds (show (0 : ℝ) < (z : ℂ).im from z.im_pos))] with u hu
    exact (scaledX_eq u hu).symm

end Q494.Modular




