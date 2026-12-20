import Q494.EtaFrickePower

namespace Q494.Eta
open ModularForm EisensteinSeries
open Complex hiding eta
open UpperHalfPlane hiding I
open scoped Real

theorem eta50_log_scaled (a z : ℂ) (h : 0 < (a*z).im) :
    logDeriv (fun w : ℂ => eta (a*w)) z =
      (π * I / 12) * E2 (⟨a*z,h⟩ : UpperHalfPlane) * a := by
  have hd : HasDerivAt (fun w : ℂ => a*w) a z := by
    simpa using (hasDerivAt_id' z).const_mul a
  have he : DifferentiableAt ℂ eta ((fun w : ℂ => a*w) z) :=
    differentiableAt_eta_of_mem_upperHalfPlaneSet h
  change logDeriv (eta ∘ (fun w : ℂ => a*w)) z = _
  rw [logDeriv_comp he hd.differentiableAt, hd.deriv]
  exact congrArg (fun t : ℂ => t * a) (logDeriv_eta_eq_E2 ⟨a*z,h⟩)

end Q494.Eta
