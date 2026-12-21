import Q494.SunTraceHolo
import Q494.ModularSunInvariant
import Q494.ModularPrincipalActual

namespace Q494.Modular
open Q494.Eta UpperHalfPlane

theorem sun_trace_mem {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) (p : ℕ) [Fact p.Prime] (hn : ¬ (p : ℤ) ∣ 10)
    (hz0 : ∀ z : ℂ, 0 < z.im → actualX z = 0 → sunTheta sunU z = 0)
    (hi : ∀ i : Option (ZMod p), ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z) :
    (fun z : ℍ => actualX z * sunHeckeTrace p z) ∈ modularPlus principalGroup := by
  apply principal_group_mem (fun z => actualX z * sunHeckeTrace p z)
  · intro τ
    exact (sun_trace_holo p hz0 hi τ τ.im_pos).differentiableAt.mdifferentiableAt.comp
      τ (UpperHalfPlane.mdifferentiable_coe τ)
  · intro d χ hl W hw z hz
    exact congrArg₂ (· * ·) (sun_actual_invariant h hl hw z hz)
      (sun_hecke_invariant h hn hl hw z hz).1

theorem sun_coeff_mem {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) (p : ℕ) [Fact p.Prime] (hn : ¬ (p : ℤ) ∣ 10)
    (j : ℕ) (ha : ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => actualX w ^ (p+1) * (sunHeckeProduct p w).coeff j) z) :
    (fun z : ℍ => actualX z ^ (p+1) * (sunHeckeProduct p z).coeff j) ∈
      modularPlus principalGroup := by
  apply principal_group_mem (fun z => actualX z ^ (p+1) * (sunHeckeProduct p z).coeff j)
  · intro τ
    exact (ha τ τ.im_pos).differentiableAt.mdifferentiableAt.comp
      τ (UpperHalfPlane.mdifferentiable_coe τ)
  · intro d χ hl W hw z hz
    rw [sun_actual_invariant h hl hw z hz,(sun_hecke_invariant h hn hl hw z hz).2 j]

end Q494.Modular


