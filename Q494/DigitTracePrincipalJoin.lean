import Q494.DigitTraceGrowth
import Q494.DigitTracePrincipal

namespace Q494.Modular
open Filter Function.Periodic UpperHalfPlane Polynomial
open scoped Topology

theorem digit_trace_principal (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (hf : (fun z : ℍ => Eta.actualX (z : ℂ) *
      ∑ i : Option (ZMod p), traceRoot p (sunH sunU) (hecke p i) (z : ℂ)) ∈ modularPlus principalGroup)
    (hx : (fun z : ℍ => Eta.actualX (z : ℂ)) ∈ modularPlus principalGroup) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ p ∧ ∀ z : ℍ, Eta.actualX (z : ℂ) *
      (∑ i : Option (ZMod p), traceRoot p (sunH sunU) (hecke p i) (z : ℂ)) =
        P.eval (Eta.actualX (z : ℂ)) := by
  have hg := digit_growth p (by omega) (sunH sunU) Eta.XCert.sunH_limit
    (fun z : ℍ => (z : ℂ)) digit_principal_q (fun z => digit_principal_ne (z : ℂ))
  apply digit_principal_of_limit _ hf hx p 1
  exact digit_growth_sum p (by omega) (fun z : ℍ => qParam 1 (z : ℂ))
    (fun z => Eta.actualX (z : ℂ)) (fun z i => traceRoot p (sunH sunU) (hecke p i) (z : ℂ))
    digit_principal_q (Eta.XCert.sunX_limit _ digit_principal_q) hg.1 hg.2

theorem digit_symm_principal (p : ℕ) [Fact p.Prime] (hp : 7 < p) (j : ℕ)
    (hf : (fun z : ℍ => Eta.actualX (z : ℂ) ^ (p+1) *
      ((∏ i : Option (ZMod p), (X - C (traceRoot p (sunH sunU) (hecke p i) (z : ℂ)))).coeff j))
        ∈ modularPlus principalGroup)
    (hx : (fun z : ℍ => Eta.actualX (z : ℂ)) ∈ modularPlus principalGroup) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 2*p ∧ ∀ z : ℍ, Eta.actualX (z : ℂ) ^ (p+1) *
      ((∏ i : Option (ZMod p), (X - C (traceRoot p (sunH sunU) (hecke p i) (z : ℂ)))).coeff j) =
        P.eval (Eta.actualX (z : ℂ)) := by
  have hg := digit_growth p (by omega) (sunH sunU) Eta.XCert.sunH_limit
    (fun z : ℍ => (z : ℂ)) digit_principal_q (fun z => digit_principal_ne (z : ℂ))
  obtain ⟨c,hc⟩ := digit_growth_symm p (by omega) (fun z : ℍ => qParam 1 (z : ℂ))
    (fun z => Eta.actualX (z : ℂ)) (fun z i => traceRoot p (sunH sunU) (hecke p i) (z : ℂ))
    digit_principal_q (Eta.XCert.sunX_limit _ digit_principal_q) hg.1 hg.2 j
  exact digit_principal_of_limit _ hf hx (2*p) c hc

end Q494.Modular

