import Q494.EtaScaledX
import Q494.LocalParamActual

namespace Q494.Modular
open Function UpperHalfPlane Q494.Eta Q494.Eta.XCert

theorem transfer56_H_mem :
    (scaledX ∘ (fun z : ℍ => Periodic.qParam 1 (z : ℂ)),
      PowerSeries.map (Int.castRingHom ℂ) integralX) ∈
        ParamGerm.ring atImInfty (fun z : ℍ => Periodic.qParam 1 (z : ℂ)) := by
  have h : scaledX ∘ (fun z : ℍ => Periodic.qParam 1 (z : ℂ)) =
      (fun z : ℍ => Periodic.qParam 1 (z : ℂ) * actualX (z : ℂ)) := by
    funext z
    exact scaledX_eq (z : ℂ) z.im_pos
  rw [h]
  exact actual_qX_mem

end Q494.Modular
