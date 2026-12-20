import Q494.SchwarzQJet

namespace Q494
open Filter Topology

theorem schwarz56_exp_jet (F H : ℂ → ℂ) (z c : ℂ)
    (ha : AnalyticAt ℂ H (Complex.exp (c*z)))
    (hf : ∀ᶠ u in 𝓝 z, Complex.exp (c*u) * F u = H (Complex.exp (c*u))) :
    let q := Complex.exp (c*z)
    q * deriv F z = c * schwarzShift H q ∧
    q * deriv (deriv F) z = c^2 * schwarzShift (schwarzShift H) q ∧
    q * deriv (deriv (deriv F)) z =
      c^3 * schwarzShift (schwarzShift (schwarzShift H)) q := by
  refine schwarz_q_jet (fun u => Complex.exp (c*u)) F H z c
    (Complex.exp_ne_zero _) ?_ ha hf
  filter_upwards with u
  have h := (Complex.hasDerivAt_exp (c*u)).comp u ((hasDerivAt_id' u).const_mul c)
  exact ⟨h.differentiableAt, h.deriv.trans (by simp [mul_comm])⟩

theorem schwarz56_shift_at_zero (H : ℂ → ℂ) :
    schwarzShift H 0 = -H 0 ∧ schwarzShift (schwarzShift H) 0 = H 0 ∧
    schwarzShift (schwarzShift (schwarzShift H)) 0 = -H 0 := by
  simp [schwarzShift]

theorem schwarz56_shift_deriv_zero (H : ℂ → ℂ) (ha : AnalyticAt ℂ H 0) :
    deriv (schwarzShift H) 0 = 0 := by
  have h := ((hasDerivAt_id' (0 : ℂ)).mul
    ha.deriv.differentiableAt.hasDerivAt).sub ha.differentiableAt.hasDerivAt
  exact h.deriv.trans (by simp)

end Q494
