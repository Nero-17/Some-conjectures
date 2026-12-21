import Mathlib

open UpperHalfPlane Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups
noncomputable section
namespace Q494

def modularOther : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 10 →
      ∀ z : ℍ, f (γ • z) = f z) ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
      (∀ γ : SL(2, ℤ), γ ∉ CongruenceSubgroup.Gamma0 10 →
        IsBoundedAtImInfty (fun z : ℍ => f (γ • z)))}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ => mdifferentiableAt_const,
    fun _ _ => atImInfty.const_boundedAtFilter (0 : ℂ)⟩
  one_mem' := ⟨fun _ _ _ => rfl, fun _ => mdifferentiableAt_const,
    fun _ _ => atImInfty.const_boundedAtFilter (1 : ℂ)⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun γ h z => congrArg₂ (· + ·) (hf.1 γ h z) (hg.1 γ h z),
      hf.2.1.add hg.2.1, fun γ h => (hf.2.2 γ h).add (hg.2.2 γ h)⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨fun γ h z => congrArg₂ (· * ·) (hf.1 γ h z) (hg.1 γ h z),
      hf.2.1.mul hg.2.1, fun γ h => (hf.2.2 γ h).mul (hg.2.2 γ h)⟩
  algebraMap_mem' c := ⟨fun _ _ _ => rfl, fun _ => mdifferentiableAt_const,
    fun _ _ => atImInfty.const_boundedAtFilter c⟩

def modularPlus (G : Subgroup (GL (Fin 2) ℝ)) : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | (∀ γ : GL (Fin 2) ℝ, γ ∈ G → ∀ z : ℍ, f (γ • z) = f z) ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ => mdifferentiableAt_const⟩
  one_mem' := ⟨fun _ _ _ => rfl, fun _ => mdifferentiableAt_const⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun γ h z => congrArg₂ (· + ·) (hf.1 γ h z) (hg.1 γ h z), hf.2.add hg.2⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨fun γ h z => congrArg₂ (· * ·) (hf.1 γ h z) (hg.1 γ h z), hf.2.mul hg.2⟩
  algebraMap_mem' _ := ⟨fun _ _ _ => rfl, fun _ => mdifferentiableAt_const⟩

end Q494
