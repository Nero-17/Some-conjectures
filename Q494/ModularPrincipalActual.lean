import Q494.ModularPrincipalGroup
import Q494.ModularPrincipalProduct
import Q494.ModularPrincipalHolo
import Q494.SunLaws

namespace Q494
open UpperHalfPlane Modular Eta

theorem principal_actual_mem {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) :
    (fun z : ℍ => actualX (z : ℂ)) ∈ modularPlus principalGroup := by
  apply principal_group_mem actualX actualX_mdifferentiable
  intro d χ hl W hw z hz
  exact sun_actual_invariant h hl hw z hz

theorem principal_product_mem {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) (y : ℂ) :
    (fun z : ℍ => principalProduct y (z : ℂ)) ∈ modularPlus principalGroup := by
  apply principal_group_mem (principalProduct y) (principal_product_holo y)
  intro d χ hl W hw z hz
  exact principalProduct_invariant h hl hw y z hz

end Q494
