import Q494.ModularConstantBound
import Q494.ModularPrincipal

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup Filter
open scoped MatrixGroups
namespace Q494

theorem modular_plus_constant (G : Subgroup (GL (Fin 2) ℝ))
    (hG : (Gamma0 10 : Subgroup (GL (Fin 2) ℝ)) ≤ G)
    (hcusp : ∀ γ : SL(2, ℤ), γ ∉ Gamma0 10 →
      ∃ g ∈ G, Tendsto (fun z : ℍ => g • (γ • z)) atImInfty atImInfty)
    (f : ℍ → ℂ) (hf : f ∈ modularPlus G)
    (hb : Asymptotics.IsBigO atImInfty f (fun _ => (1 : ℂ))) :
    ∀ z w, f z = f w := by
  apply modular_constant_of_bounded f _ hb
  refine ⟨?_, hf.2, ?_⟩
  · intro γ hγ z
    exact hf.1 (mapGL ℝ γ) (hG ⟨γ, hγ, rfl⟩) z
  · intro γ hγ
    obtain ⟨g,hg,ht⟩ := hcusp γ hγ
    have he : (fun z : ℍ => f (γ • z)) = f ∘ (fun z : ℍ => g • (γ • z)) :=
      funext fun z => (hf.1 g hg (γ • z)).symm
    rw [he]
    simpa only [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff,
      Function.comp_apply, Pi.one_apply, norm_one, mul_one] using hb.comp_tendsto ht

end Q494
