import Mathlib

namespace Q494

open Matrix UpperHalfPlane Filter Topology
open scoped MatrixGroups

theorem schwarz_actual_gl (G : GL (Fin 2) ℝ) (hG : 0 < G.det.val) (z : ℍ) :
    ∃ (g : ℂ → ℂ) (a b c d : ℂ), g (z : ℂ) = ↑(G • z) ∧
      (∀ u, g u = (a*u+b)/(c*u+d)) ∧ a*d-b*c ≠ 0 ∧ c*(z : ℂ)+d ≠ 0 ∧
      ∀ᶠ u in 𝓝 (z : ℂ), ∃ v : ℍ, (v : ℂ) = u ∧ g u = ↑(G • v) := by
  refine ⟨fun u => UpperHalfPlane.num G u / UpperHalfPlane.denom G u,
    G 0 0, G 0 1, G 1 0, G 1 1, (coe_smul_of_det_pos hG z).symm,
    fun _ => rfl, ?_, denom_ne_zero G z, ?_⟩
  · have hd : G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0 := by
      simpa only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        using hG.ne'
    exact_mod_cast hd
  · have hp : ∀ᶠ u : ℂ in 𝓝 (z : ℂ), 0 < u.im :=
      Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds z.im_pos)
    filter_upwards [hp] with u hu
    exact ⟨⟨u, hu⟩, rfl, (coe_smul_of_det_pos hG ⟨u, hu⟩).symm⟩

end Q494

