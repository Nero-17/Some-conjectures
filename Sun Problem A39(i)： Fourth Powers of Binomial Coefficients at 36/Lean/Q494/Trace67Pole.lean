import Q494.DigitTracePrincipalJoin
import Q494.SunTraceMem

namespace Q494.Modular
open UpperHalfPlane Q494.Eta Polynomial

open Filter Function.Periodic
open scoped Topology
theorem trace67_principal (p : ℕ) [Fact p.Prime] (hp : 1 < p)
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


/-- The trace extends polynomially in the quotient coordinate. The second
polynomial extends X times its fourth power, giving the quarter-order bound. -/
theorem trace67_pole {p : ℕ} [Fact p.Prime] (hp : 1 < p)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (hn : ¬ (p : ℤ) ∣ 10)
    (hz0 : ∀ z : ℂ, 0 < z.im → actualX z = 0 → sunTheta sunU z = 0)
    (hi : ∀ i : Option (ZMod p), ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z)
    (hx : ∃ w : ℍ, actualX (w : ℂ) = 0) :
    ∃ Q R : Polynomial ℂ, ∀ z : ℍ, actualX (z : ℂ) ≠ 0 →
      sunHeckeTrace p (z : ℂ) = Q.eval (actualX (z : ℂ)) ∧
      actualX (z : ℂ) * sunHeckeTrace p (z : ℂ) ^ 4 = R.eval (actualX (z : ℂ)) := by
  obtain ⟨P, _, he⟩ := trace67_principal p hp
    (sun_trace_mem h p hn hz0 hi) (principal_actual_mem h)
  obtain ⟨w, hw⟩ := hx
  have h0 : P.eval 0 = 0 := by
    have e := he w
    rw [hw, zero_mul] at e
    exact e.symm
  have hd : X - C (0 : ℂ) ∣ P := dvd_iff_isRoot.mpr h0
  rw [map_zero, sub_zero] at hd
  obtain ⟨Q, hQ⟩ := hd
  refine ⟨Q, X * Q ^ 4, fun z hz => ?_⟩
  have eq : sunHeckeTrace p (z : ℂ) = Q.eval (actualX (z : ℂ)) := by
    apply mul_left_cancel₀ hz
    have e := he z
    rw [hQ, eval_mul, eval_X] at e
    exact e
  exact ⟨eq, by rw [eq, eval_mul, eval_X, eval_pow]⟩

end Q494.Modular

