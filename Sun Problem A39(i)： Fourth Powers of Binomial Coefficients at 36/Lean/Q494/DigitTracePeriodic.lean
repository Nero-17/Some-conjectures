import Q494.ModularPrincipalGroup

namespace Q494
open UpperHalfPlane Filter Modular
open scoped Topology MatrixGroups

theorem digit_principal_periodic (f : ℍ → ℂ) (hf : f ∈ modularPlus principalGroup) :
    Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (1 : ℂ) := by
  let W : IntMat := !![1,1;0,1]
  obtain ⟨g,hg,he⟩ := principal_action W (by norm_num [W, Matrix.det_fin_two])
  have hmem : g ∈ principalGroup := by
    apply Subgroup.subset_closure
    exact ⟨1,1,W,Or.inl ⟨rfl,rfl⟩,by norm_num [InW10, W, Matrix.det_fin_two],hg⟩
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w+1).im := by simpa using hw
    have heq : g • (⟨w,hw⟩ : ℍ) = (⟨w+1,hw'⟩ : ℍ) := by
      apply UpperHalfPlane.ext
      rw [he]
      change fracAct W w = w+1
      simp [fracAct, rowValue, W]
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw',
      ofComplex_apply_of_im_pos hw]
    rw [← heq]
    exact hf.1 g hmem _
  · have hw' : (w+1).im ≤ 0 := by simpa using le_of_not_gt hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw',
      ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

theorem digit_principal_q :
    Tendsto (fun z : ℍ => Function.Periodic.qParam 1 (z : ℂ)) atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 1)

theorem digit_principal_ne (z : ℂ) : Function.Periodic.qParam 1 z ≠ 0 :=
  Complex.exp_ne_zero _

end Q494

