import Q494.DigitTracePrincipal
import Q494.ModularPrincipalActual
import Q494.SchwarzActualMem
import Q494.SchwarzActualOrder
import Q494.SunOrderFinal

namespace Q494
open UpperHalfPlane Modular Eta Filter Function.Periodic
open scoped Topology

theorem trace50_rational {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) {c : ℂ}
    (hl : Tendsto (fun z : ℍ => (qParam 1 (z : ℂ))^4 * schwarzActual actualX (z : ℂ))
      atImInfty (𝓝 c)) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ 4 ∧
      ∀ z : ℍ, schwarzActual actualX (z : ℂ) = Q.eval (actualX (z : ℂ)) := by
  refine digit_principal_of_limit (fun z : ℍ => schwarzActual actualX (z : ℂ))
    ?_ (principal_actual_mem h) 4 c hl
  apply schwarz_actual_mem actualX (fun _ hz => actualX_analytic hz)
  · intro z hz
    exact schwarz_actual_order actualX z (actualX_analytic hz)
      (fun hx => (sun_order_zero h hz hx).1) (sun_order_plus h hz)
      (sun_order_minus h hz) (sun_deriv_ne h hz)
  · intro d χ hd W hw z hz
    exact sun_actual_invariant h hd hw z hz

end Q494
