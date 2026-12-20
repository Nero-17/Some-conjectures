import Q494.DigitTraceAnalytic
import Q494.LocalParamLimit

namespace Q494.Modular
open Filter Function.Periodic UpperHalfPlane
open scoped Topology

theorem digit_principal_of_limit (f : ℍ → ℂ) (hf : f ∈ modularPlus principalGroup)
    (hx : (fun z : ℍ => Eta.actualX (z : ℂ)) ∈ modularPlus principalGroup) (n : ℕ) (c : ℂ)
    (hl : Tendsto (fun z : ℍ => (qParam 1 (z : ℂ))^n * f z) atImInfty (𝓝 c)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ z : ℍ, f z = P.eval (Eta.actualX (z : ℂ)) := by
  obtain ⟨F,ha,_,he⟩ := digit_principal_analytic f hf n c hl
  obtain ⟨H,hb,h1,hh⟩ := digit_principal_analytic _ hx 1 1
    (by simpa only [pow_one] using Eta.XCert.sunX_limit (fun z : ℍ => (z : ℂ)) digit_principal_q)
  exact principal_polynomial _ principal_group_constant digit_principal_q
    (Eventually.of_forall fun z => digit_principal_ne (z : ℂ)) hf hx n F H ha hb h1 he
    (by simpa only [pow_one] using hh)

end Q494.Modular

