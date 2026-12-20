import Q494.ModularConstant
import Q494.ModularConstantAlgebra

open UpperHalfPlane CongruenceSubgroup ModularForm Matrix
open scoped ModularForm Manifold MatrixGroups

namespace Q494

theorem modular_constant_of_bounded (f : ℍ → ℂ) (hf : f ∈ modularOther)
    (hb : Asymptotics.IsBigO UpperHalfPlane.atImInfty f (fun _ => (1 : ℂ)))
    (z w : ℍ) : f z = f w := by
  have hi : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 10 → ∀ t : ℍ, f (γ • t) = f t := hf.1
  have hs (γ : SL(2, ℤ)) : f ∣[(0 : ℤ)] γ = fun t => f (γ • t) := by
    simp [SL_slash_def]
  refine modular_constant_raw f ?_ hf.2.1 ?_ z w
  · rintro _ ⟨γ, hγ, rfl⟩
    exact (hs γ).trans (funext (hi γ hγ))
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
    intro γ _
    rw [hs]
    by_cases hγ : γ ∈ Gamma0 10
    · rw [show (fun t : ℍ => f (γ • t)) = f from funext (hi γ hγ)]
      simpa only [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff,
        Pi.one_apply, norm_one, mul_one] using hb
    · exact hf.2.2 γ hγ

end Q494
