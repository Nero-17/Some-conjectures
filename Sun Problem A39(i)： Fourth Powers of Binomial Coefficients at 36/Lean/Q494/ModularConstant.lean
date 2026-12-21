import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm Manifold MatrixGroups

namespace Q494

theorem modular_constant (f : ModularForm (Gamma0 10) 0) (z w : ℍ) :
    f z = f w := by
  obtain ⟨c, h⟩ := ModularForm.eq_const_of_weight_zero f
  exact (congrFun h z).trans (congrFun h w).symm

theorem modular_constant_raw (f : ℍ → ℂ)
    (hinv : ∀ γ ∈ (Gamma0 10 : Subgroup (GL (Fin 2) ℝ)), f ∣[(0 : ℤ)] γ = f)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hc : ∀ c : OnePoint ℝ, IsCusp c (Gamma0 10) → c.IsBoundedAt f 0)
    (z w : ℍ) : f z = f w := by
  let F : ModularForm (Gamma0 10) 0 :=
    { toFun := f
      slash_action_eq' := hinv
      holo' := hh
      bdd_at_cusps' := fun {c} h => hc c h }
  exact modular_constant F z w

end Q494
