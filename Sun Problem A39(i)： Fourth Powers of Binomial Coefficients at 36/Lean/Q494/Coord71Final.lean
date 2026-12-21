import Q494.Coord71Generate
import Q494.Coord71GrowthOther
import Q494.DigitTracePrincipal
import Q494.ModularPrincipalActual

namespace Q494.Modular
open Q494.Eta Filter Function UpperHalfPlane Polynomial
open scoped Topology

theorem coord71_h_generates {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) (f : ℍ → ℂ) :
    Coord71Regular f ↔ ∃ P : Polynomial ℂ, ∀ z : ℍ,
      f z = P.eval (quotient ModularForm.eta hRow z) := by
  have hm := coord71_h_other h
  refine ⟨coord71_polynomial hm f, ?_⟩
  rintro ⟨P,hp⟩
  rw [show f = fun z : ℍ => P.eval (quotient ModularForm.eta hRow z) from funext hp]
  obtain ⟨H,hH,_,he⟩ := coord71_h_principal
  clear hp f
  induction P using Polynomial.induction_on' with
  | add P Q ih iq =>
    obtain ⟨ha,n,F,hF,ef⟩ := ih
    obtain ⟨hb,m,G,hG,eg⟩ := iq
    simp only [eval_add]
    refine ⟨modularOther.add_mem ha hb, n+m, fun q => q^m * F q + q^n * G q,
      ((analyticAt_id.pow m).mul hF).add ((analyticAt_id.pow n).mul hG), ?_⟩
    filter_upwards [ef,eg] with z hz hw
    rw [← hz,← hw,pow_add]
    ring
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    refine ⟨modularOther.mul_mem (modularOther.algebraMap_mem c)
      (modularOther.pow_mem hm n), n, fun q => c * H q ^ n,
      analyticAt_const.mul (hH.pow n), ?_⟩
    filter_upwards with z
    rw [← he]
    ring

theorem coord71_plus_generates {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) (f : ℍ → ℂ)
    (hf : f ∈ modularPlus principalGroup) (n : ℕ) (F : ℂ → ℂ)
    (ha : AnalyticAt ℂ F 0)
    (he : ∀ᶠ z : ℍ in atImInfty, (Periodic.qParam 1 (z : ℂ))^n * f z =
      F (Periodic.qParam 1 (z : ℂ))) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ z : ℍ, f z = P.eval (1 / sunT sunU z) := by
  have ht : Tendsto (fun z : ℍ => (Periodic.qParam 1 (z : ℂ))^n * f z) atImInfty (𝓝 (F 0)) := (ha.continuousAt.tendsto.comp digit_principal_q).congr' (he.mono fun _ hz => hz.symm)
  obtain ⟨P,hp,hval⟩ := digit_principal_of_limit f hf (principal_actual_mem h) n (F 0) ht
  refine ⟨P,hp,fun z => ?_⟩
  change f z = P.eval (1 / (1 / actualX z))
  rw [one_div, one_div, inv_inv, hval]

end Q494.Modular

