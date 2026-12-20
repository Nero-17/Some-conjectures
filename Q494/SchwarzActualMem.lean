import Q494.ModularPrincipalGroup
import Q494.SchwarzActualTransform
import Q494.SunAction

namespace Q494
open UpperHalfPlane Modular Filter Topology
open scoped Manifold

theorem schwarz_actual_mem (X : ℂ → ℂ)
    (ha : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ X z)
    (hf : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ (schwarzActual X) z)
    (hi : ∀ {d χ : ℤ}, cmLabel d χ → ∀ {W : IntMat}, InW10 d W →
      ∀ z : ℂ, 0 < z.im → X (fracAct W z) = X z) :
    (fun z : ℍ => schwarzActual X (z : ℂ)) ∈ modularPlus principalGroup := by
  apply principal_group_mem (schwarzActual X)
  · intro z
    exact (hf (z : ℂ) z.im_pos).differentiableAt.mdifferentiableAt.comp
      z (UpperHalfPlane.mdifferentiable_coe z)
  intro d χ hd W hw z hz
  have hp : 0 < W.det := by
    rw [hw.1]
    rcases hd with h|h|h|h <;> omega
  obtain ⟨hn, hy⟩ := positive_action W z hp hz
  have hdet : (W 0 0 : ℂ) * W 1 1 - (W 0 1 : ℂ) * W 1 0 ≠ 0 := by
    rw [Matrix.det_fin_two] at hp
    exact_mod_cast hp.ne'
  refine schwarz_actual_transform X (fracAct W) _ _ _ _ z hdet hn
    (Eventually.of_forall fun _ => rfl) (ha z hz) (ha _ hy) ?_
  have hu : ∀ᶠ u : ℂ in 𝓝 z, 0 < u.im :=
    Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hz)
  exact hu.mono fun u h => hi hd hw u h

end Q494

