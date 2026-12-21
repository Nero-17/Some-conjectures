import Q494.EtaE2S

namespace Q494.Eta
open ModularForm ModularGroup
open Complex hiding eta
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

private def sinv (z : ℂ) := -z⁻¹

private lemma simage (u : UpperHalfPlane) :
    sinv u = ((S • u : UpperHalfPlane) : ℂ) := by
  rw [modular_S_smul]
  change - (u : ℂ)⁻¹ = (-(u : ℂ))⁻¹
  rw [inv_neg]

private lemma spos {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    sinv z ∈ upperHalfPlaneSet := by
  let u : UpperHalfPlane := ⟨z,hz⟩
  change sinv u ∈ upperHalfPlaneSet
  rw [simage]
  exact (S • u : UpperHalfPlane).im_pos

private lemma sderiv {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    HasDerivAt sinv (1 / z^2) z := by
  have hn : z ≠ 0 := (UpperHalfPlane.mk z hz).ne_zero
  simpa [sinv, one_div, inv_pow] using (hasDerivAt_inv hn).neg

private lemma sdiff {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ (eta ∘ sinv) z :=
  (differentiableAt_eta_of_mem_upperHalfPlaneSet (spos hz)).comp z
    (sderiv hz).differentiableAt

private lemma sLog (u : UpperHalfPlane) :
    logDeriv (eta ∘ sinv) (u : ℂ) =
      logDeriv eta (u : ℂ) + 1 / (2 * (u : ℂ)) := by
  have hu : (u : ℂ) ∈ upperHalfPlaneSet := u.im_pos
  rw [logDeriv_comp (differentiableAt_eta_of_mem_upperHalfPlaneSet (spos hu))
      (sderiv hu).differentiableAt, (sderiv hu).deriv, simage,
      logDeriv_eta_eq_E2, logDeriv_eta_eq_E2, mul_one_div]
  exact e2_fricke u

private lemma sLogPow : Set.EqOn
    (logDeriv (fun z : ℂ => (eta ∘ sinv) z ^ 24))
    (logDeriv (fun z : ℂ => z^12 * eta z^24)) upperHalfPlaneSet := by
  intro z hz
  have hn : z ≠ 0 := (UpperHalfPlane.mk z hz).ne_zero
  have hd := differentiableAt_eta_of_mem_upperHalfPlaneSet hz
  have he : logDeriv (eta ∘ sinv) z = logDeriv eta z + 1 / (2*z) :=
    sLog ⟨z,hz⟩
  rw [logDeriv_fun_pow (sdiff hz), he,
    logDeriv_mul (f := fun t : ℂ => t^12) (g := fun t => eta t^24) z
      (pow_ne_zero _ hn) (pow_ne_zero _ (eta_ne_zero hz)) (by fun_prop) (hd.pow 24),
    logDeriv_pow, logDeriv_fun_pow hd]
  push_cast
  field_simp
  <;> ring

theorem eta_fricke_pow (z : ℂ) (hz : 0 < z.im) :
    eta (-1/z)^24 = z^12 * eta z^24 := by
  have hd : DifferentiableOn ℂ (fun t : ℂ => (eta ∘ sinv) t ^ 24) upperHalfPlaneSet :=
    fun _ ht => ((sdiff ht).pow 24).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun t : ℂ => t^12 * eta t^24) upperHalfPlaneSet := by
    intro t ht
    exact (((show DifferentiableAt ℂ (fun x : ℂ => x) t by fun_prop).pow 12).mul
      ((differentiableAt_eta_of_mem_upperHalfPlaneSet ht).pow 24)).differentiableWithinAt
  obtain ⟨c,_,hc⟩ := (logDeriv_eqOn_iff hd hg isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun t ht => mul_ne_zero (pow_ne_zero _ (UpperHalfPlane.mk t ht).ne_zero)
      (pow_ne_zero _ (eta_ne_zero ht)))
    (fun _ ht => pow_ne_zero _ (eta_ne_zero (spos ht)))).mp sLogPow
  have hi : I ∈ upperHalfPlaneSet := by change 0 < I.im; simp
  have hi12 : I^12 = 1 := by
    rw [show 12 = 2 * 6 by decide, pow_mul, I_sq]
    norm_num
  have hfix : sinv I = I := by simp [sinv]
  have hcI := hc hi
  simp only [Function.comp_apply, hfix, Pi.smul_apply, smul_eq_mul, hi12, one_mul] at hcI
  have hc1 : c = 1 := mul_right_cancel₀ (pow_ne_zero 24 (eta_ne_zero hi))
    (hcI.symm.trans (one_mul _).symm)
  have h := hc (show z ∈ upperHalfPlaneSet from hz)
  simpa [hc1, sinv, div_eq_mul_inv] using h

end
end Q494.Eta
