import Q494.ModularPrincipalPlus
import Q494.ModularPrincipalAction
import Q494.ModularPrincipalOrbit
import Q494.SunCosets

namespace Q494
open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup Modular
open scoped MatrixGroups Manifold
noncomputable section

def principalGroup : Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.closure {g | ∃ (d χ : ℤ) (W : IntMat), cmLabel d χ ∧ InW10 d W ∧
    g.val = W.map (Int.castRingHom ℝ)}

theorem principal_group_mem (f : ℂ → ℂ)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => f (z : ℂ)))
    (hi : ∀ {d χ : ℤ}, cmLabel d χ → ∀ {W : IntMat}, InW10 d W →
      ∀ z : ℂ, 0 < z.im → f (fracAct W z) = f z) :
    (fun z : ℍ => f (z : ℂ)) ∈ modularPlus principalGroup := by
  let S : Subgroup (GL (Fin 2) ℝ) :=
    { carrier := {g | ∀ z : ℍ, f ((g • z : ℍ) : ℂ) = f (z : ℂ)}
      one_mem' := by intro z; simp
      mul_mem' := by
        intro a b ha' hb z
        rw [mul_smul, ha' (b • z), hb z]
      inv_mem' := by
        intro a h z
        simpa using (h (a⁻¹ • z)).symm }
  have hs : principalGroup ≤ S := by
    rw [principalGroup, Subgroup.closure_le]
    rintro g ⟨d,χ,W,hd,hw,hg⟩
    have hpos : 0 < W.det := by
      rw [hw.1]
      rcases hd with h|h|h|h <;> omega
    obtain ⟨g',hg',he⟩ := principal_action W hpos
    have eq : g = g' := Units.ext (hg.trans hg'.symm)
    subst g'
    intro z
    rw [he z]
    exact hi hd hw (z : ℂ) z.im_pos
  exact ⟨fun g hg => hs hg, ha⟩

theorem principal_group_constant :
    ∀ f ∈ modularPlus principalGroup, Asymptotics.IsBigO atImInfty f (fun _ => (1 : ℂ)) →
      ∀ z w, f z = f w := by
  have hG : (Gamma0 10 : Subgroup (GL (Fin 2) ℝ)) ≤ principalGroup := by
    rintro _ ⟨γ,hγ,rfl⟩
    apply Subgroup.subset_closure
    refine ⟨1,1,γ.val,Or.inl ⟨rfl,rfl⟩,⟨γ.property,one_dvd _,one_dvd _,?_⟩,rfl⟩
    change (γ.val 1 0 : ZMod 10) = 0 at hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  apply modular_plus_constant principalGroup hG
  apply principal_orbit principalGroup hG
  intro W hW
  have h : ∃ d χ : ℤ, cmLabel d χ ∧ InW10 d W ∧ 0 < W.det := by
    rcases hW with rfl|rfl|rfl|rfl
    · exact ⟨1,1,by norm_num [cmLabel, InW10, Matrix.det_fin_two]⟩
    · exact ⟨10,-1,by norm_num [cmLabel, InW10, Matrix.det_fin_two]⟩
    · exact ⟨5,-1,by norm_num [cmLabel, InW10, Matrix.det_fin_two]⟩
    · exact ⟨2,1,by norm_num [cmLabel, InW10, Matrix.det_fin_two]⟩
  obtain ⟨d,χ,hd,hw,hpos⟩ := h
  obtain ⟨g,hg,_⟩ := principal_action W hpos
  exact ⟨g,Subgroup.subset_closure ⟨d,χ,W,hd,hw,hg⟩,hg⟩

end
end Q494

