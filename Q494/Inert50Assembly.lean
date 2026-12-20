import Q494.Inert50Clear
import Q494.Inert50Holo
import Q494.DigitTracePrincipal
import Q494.SunTraceMem
import Q494.SunInvHCore

namespace Q494.Modular
open Q494.Eta UpperHalfPlane Filter Topology Function Polynomial

theorem inertSun_product {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) (p : ℕ)
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ sunInvH z)
    (hi : ∀ j : ℕ, j ≤ 32 → ∀ g χ : ℤ, cmLabel g χ → ∀ W : IntMat, InW10 g W →
      ∀ z : ℂ, 0 < z.im →
      inertClear (p-1) (inertSunN p) sunInvH j (fracAct W z) =
      inertClear (p-1) (inertSunN p) sunInvH j z)
    {a b : ℂ} (hn : Tendsto (inertSunN p) (comap Complex.im atTop) (𝓝 a))
    (hD : Tendsto (fun z : ℍ => Periodic.qParam 1 z * sunInvH z)
      atImInfty (𝓝 b)) :
    ∃ P : Polynomial (Polynomial ℂ), ∀ z : ℂ, 0 < z.im →
      actualX z ≠ 0 → sunTheta sunU z ≠ 0 →
      (∏ i, (C ((31 : ℂ)^(p-1)) * X -
        C ((31 : ℂ)^(p-1) * (slashEven (p-1) (inertSunN p) (hecke 31 i) z /
          sunTheta sunU z ^ (p-1))))) =
        P.map (eval₂RingHom (RingHom.id ℂ) (1 / actualX z)) := by
  apply inert_poly_of_clear (p-1) (inertSunN p) sunInvH (sunTheta sunU)
    (fun _ _ _ _ => rfl)
  intro j hj
  have hx : (fun z : ℍ => actualX z) ∈ modularPlus principalGroup := by
    apply principal_group_mem actualX
    · exact actualX_mdifferentiable
    · intro g χ hl W hw z hz
      exact sun_actual_invariant h hl hw z hz
  have hf : (fun z : ℍ => inertClear (p-1) (inertSunN p) sunInvH j z) ∈
      modularPlus principalGroup := by
    apply principal_group_mem (inertClear (p-1) (inertSunN p) sunInvH j)
    · exact inertSunClear_holo h p sunInvH hd j
    · intro g χ hl W hw z hz
      exact hi j hj g χ hl W hw z hz
  obtain ⟨w,hw⟩ := inertClear_cusp (p-1) (inertSunN p) sunInvH j hj hn
    (Eta.XCert.sunX_limit (fun z : ℍ => (z : ℂ)) digit_principal_q) hD
  obtain ⟨P,hp,he⟩ := digit_principal_of_limit _ hf hx ((p-1)*32) w hw
  exact ⟨P,hp,fun z hz _ _ => he ⟨z,hz⟩⟩

end Q494.Modular
