import Q494.ModularPrincipalBridge
import Q494.ModularPrincipalUpper

namespace Q494
open Filter UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

theorem principal_orbit (G : Subgroup (GL (Fin 2) ℝ))
    (hG : (Gamma0 10 : Subgroup (GL (Fin 2) ℝ)) ≤ G)
    (hW : ∀ W : Matrix (Fin 2) (Fin 2) ℤ,
      (W = 1 ∨ W = !![0,-1;10,0] ∨ W = !![5,-3;10,-5] ∨ W = !![4,-1;10,-2]) →
      ∃ g ∈ G, g.val = W.map (Int.castRingHom ℝ)) :
    ∀ γ : SL(2, ℤ), γ ∉ Gamma0 10 →
      ∃ g ∈ G, Tendsto (fun z : UpperHalfPlane => g • (γ • z)) atImInfty atImInfty := by
  intro γ _
  obtain ⟨δ,hδ,W,hw,hc⟩ := principal_matrix γ
  obtain ⟨g,hg,he⟩ := hW W hw
  refine ⟨g * mapGL ℝ δ, G.mul_mem hg (hG ⟨δ,hδ,rfl⟩), ?_⟩
  change Tendsto (fun z : UpperHalfPlane => (g * mapGL ℝ δ) • (mapGL ℝ γ • z))
    atImInfty atImInfty
  simp_rw [← mul_smul]
  apply principal_upper
  change (g.val * δ.val.map (Int.castRingHom ℝ) * γ.val.map (Int.castRingHom ℝ)) 1 0 = 0
  rw [he]
  have h := congrArg (Int.castRingHom ℝ) hc
  simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_add, map_mul, map_zero] using h

end Q494
