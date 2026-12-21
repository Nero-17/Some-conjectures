import Q494.SunRigidity
import Q494.EtaCMFinal

namespace Q494.Modular
open Q494.Eta

theorem sunU_ten (z : ℂ) (hz : 0 < z.im) : sunU (fracAct sunTen z) = 25 / sunU z := by
  have hd : 0 < sunTen.det := by norm_num [sunTen,Matrix.det_fin_two]
  have e (x : ℂ) : fracAct sunTen x = -1 / (10*x) := by
    norm_num [fracAct,rowValue,sunTen]
  have hg (x : ℂ) (hx : 0 < x.im) :
      25 / sunU x ≠ 0 ∧ DifferentiableAt ℂ (fun w => 25 / sunU w) x := by
    obtain ⟨hn,hdx⟩ := sunU_regular x hx
    exact ⟨div_ne_zero (by norm_num) hn, (differentiableAt_const _).div hdx hn⟩
  refine sun_rigid (sunU ∘ fracAct sunTen) (fun w => 25 / sunU w)
    (sunU_comp_reg sunTen hd) hg ?_ cmTau_im_pos ?_ z hz
  · intro x hx
    rw [Function.comp_apply, e,div_pow]
    exact (eq_div_iff (pow_ne_zero 12 (sunU_regular _ hx).1)).mpr (quotient_fricke_pow x hx)
  · rw [Function.comp_apply, e]
    exact fricke_root (quotient_fricke_pow cmTau cmTau_im_pos)

theorem sun_cm_values
    (prod : ∀ y : ℂ, (y-actualX (3*cmTau))*(y-actualX (cmTau/3))*
      (y-actualX ((cmTau+1)/3))*(y-actualX ((cmTau+2)/3)) =
      Newton.phi (actualX cmTau) y)
    (hne : sunTheta sunU (cmRadical/10) ≠ 0) :
    sunT sunU (cmRadical/10) = (36:ℂ)⁻¹ ∧ sunH sunU (cmRadical/10) ≠ 0 := by
  have ht : sunT sunU (cmRadical/10) = (36:ℂ)⁻¹ := by
    rw [← one_div]
    exact (cm_from_modular_equation prod).2
  exact ⟨ht,mul_ne_zero (by rw [ht]; norm_num) hne⟩

end Q494.Modular

