import Q494.Coord71JetPrincipal
import Q494.ModularConstantBound
import Q494.ModularPrincipal
import Q494.DigitTracePeriodic

namespace Q494.Modular
open Q494.Eta Filter Function UpperHalfPlane

/-- Modular functions regular off the distinguished cusp and meromorphic there. -/
def Coord71Regular (f : ℍ → ℂ) : Prop :=
  f ∈ modularOther ∧ ∃ (n : ℕ) (F : ℂ → ℂ), AnalyticAt ℂ F 0 ∧
    ∀ᶠ z : ℍ in atImInfty, (Periodic.qParam 1 (z : ℂ))^n * f z =
      F (Periodic.qParam 1 (z : ℂ))

theorem coord71_polynomial
    (hh : (fun z : ℍ => quotient ModularForm.eta hRow z) ∈ modularOther)
    (f : ℍ → ℂ) (hf : Coord71Regular f) :
    ∃ P : Polynomial ℂ, ∀ z : ℍ, f z = P.eval (quotient ModularForm.eta hRow z) := by
  obtain ⟨hm,n,F,hF,he⟩ := hf
  obtain ⟨H,hH,h1,hq⟩ := coord71_h_principal
  obtain ⟨P,_,hp⟩ := principal_polynomial modularOther modular_constant_of_bounded
    digit_principal_q (Eventually.of_forall fun z => digit_principal_ne (z : ℂ))
    hm hh n F H hF hH h1 he (Eventually.of_forall fun z => hq z)
  exact ⟨P,hp⟩

theorem coord71_rational
    (hh : (fun z : ℍ => quotient ModularForm.eta hRow z) ∈ modularOther)
    (f g : ℍ → ℂ) (hf : Coord71Regular f) (hg : Coord71Regular g)
    (hn : ∃ z : ℍ, g z ≠ 0) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ z : ℍ,
      f z / g z = P.eval (quotient ModularForm.eta hRow z) /
        Q.eval (quotient ModularForm.eta hRow z) := by
  obtain ⟨P,hP⟩ := coord71_polynomial hh f hf
  obtain ⟨Q,hQ⟩ := coord71_polynomial hh g hg
  refine ⟨P,Q,?_,fun z => by rw [hP,hQ]⟩
  obtain ⟨z,hz⟩ := hn
  intro he
  exact hz (by rw [hQ,he,Polynomial.eval_zero])

end Q494.Modular
