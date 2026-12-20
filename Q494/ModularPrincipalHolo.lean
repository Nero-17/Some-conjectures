import Q494.SunEta

namespace Q494
open Q494.Eta Q494.Modular UpperHalfPlane
open scoped Manifold UpperHalfPlane

theorem actualX_differentiableAt {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ actualX z := by
  obtain ⟨hn, hd⟩ := sunU_regular z hz
  change DifferentiableAt ℂ (fun w => sunU w + 6 + 25 / sunU w) z
  exact (hd.add_const 6).add (differentiableAt_const _ |>.div hd hn)

theorem actualX_mdifferentiable :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => actualX τ) := by
  intro τ
  exact (actualX_differentiableAt (z := (τ : ℂ)) τ.im_pos).mdifferentiableAt.comp
    τ (UpperHalfPlane.mdifferentiable_coe τ)

theorem principal_product_holo (y : ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ =>
      (y-actualX (3*(τ : ℂ)))*(y-actualX ((τ : ℂ)/3))*
      (y-actualX (((τ : ℂ)+1)/3))*(y-actualX (((τ : ℂ)+2)/3))) := by
  intro τ
  have h : 0 < (τ : ℂ).im := τ.im_pos
  have factor (g : ℂ → ℂ) (hd : DifferentiableAt ℂ g (τ : ℂ))
      (hp : 0 < (g τ).im) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ => y - actualX (g w)) τ := by
    have hd' : DifferentiableAt ℂ (fun z => y - actualX (g z)) (τ : ℂ) :=
      (differentiableAt_const y).sub ((actualX_differentiableAt hp).comp _ hd)
    exact hd'.mdifferentiableAt.comp τ (UpperHalfPlane.mdifferentiable_coe τ)
  refine (((factor (fun z => 3*z) (by fun_prop) ?_).mul
    (factor (fun z => z/3) (by fun_prop) ?_)).mul
    (factor (fun z => (z+1)/3) (by fun_prop) ?_)).mul
    (factor (fun z => (z+2)/3) (by fun_prop) ?_)
  all_goals norm_num [Complex.div_im, Complex.mul_im, Complex.normSq_apply] <;> positivity

end Q494
