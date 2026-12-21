import Q494.SunFricke
import Q494.Eta50Analytic
import Q494.Eta50Nonzero

namespace Q494.Modular
open Filter Topology UpperHalfPlane

open Q494.Eta ModularForm

private theorem coord71_rigid (f g : ℂ → ℂ)
    (hf : ∀ z : ℂ, 0 < z.im → f z ≠ 0 ∧ DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, 0 < z.im → g z ≠ 0 ∧ DifferentiableAt ℂ g z)
    (hp : ∀ z : ℂ, 0 < z.im → f z ^ 24 = g z ^ 24)
    {a : ℂ} (ha : 0 < a.im) (he : f a = g a) (z : ℂ) (hz : 0 < z.im) :
    f z = g z := by
  have hlog : Set.EqOn (logDeriv f) (logDeriv g) upperHalfPlaneSet := by
    intro w hw
    have ev : (fun x => f x ^ 24) =ᶠ[𝓝 w] (fun x => g x ^ 24) :=
      (show ∀ᶠ x in 𝓝 w, x ∈ upperHalfPlaneSet from isOpen_upperHalfPlaneSet.mem_nhds hw).mono (fun x hx => hp x hx)
    have e : logDeriv (fun x => f x ^ 24) w = logDeriv (fun x => g x ^ 24) w := by
      unfold logDeriv
      rw [Pi.div_apply, Pi.div_apply, ev.deriv_eq, hp w hw]
    rw [logDeriv_fun_pow (hf w hw).2, logDeriv_fun_pow (hg w hw).2] at e
    exact mul_left_cancel₀ (by norm_num) e
  have df : DifferentiableOn ℂ f upperHalfPlaneSet :=
    fun w hw => (hf w hw).2.differentiableWithinAt
  have dg : DifferentiableOn ℂ g upperHalfPlaneSet :=
    fun w hw => (hg w hw).2.differentiableWithinAt
  obtain ⟨c,_,hc⟩ := (logDeriv_eqOn_iff df dg isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun w hw => (hg w hw).1) (fun w hw => (hf w hw).1)).mp hlog
  have hc' : c * g a = g a := (hc (show a ∈ upperHalfPlaneSet from ha)).symm.trans he
  have hc1 : c = 1 := mul_right_cancel₀ (hg a ha).1 (hc'.trans (one_mul _).symm)
  simpa [hc1] using hc (show z ∈ upperHalfPlaneSet from hz)



private theorem private_fricke_pow (z : ℂ) (hz : 0 < z.im) :
    quotient eta hRow (-1/(10*z)) ^ 24 * quotient eta hRow z ^ 24 = 20^24 := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have h2 : 0 < (2*z).im := by simp [Complex.mul_im]; positivity
  have h5 : 0 < (5*z).im := by simp [Complex.mul_im]; positivity
  have h10 : 0 < (10*z).im := by simp [Complex.mul_im]; positivity
  have e1 : eta z ≠ 0 := eta_ne_zero hz
  have e2 : eta (2*z) ≠ 0 := eta_ne_zero h2
  have e5 : eta (5*z) ≠ 0 := eta_ne_zero h5
  have e10 : eta (10*z) ≠ 0 := eta_ne_zero h10
  rw [h_formula, h_formula,
    show 2 * (-1/(10*z)) = -1/(5*z) by field_simp <;> ring,
    show 5 * (-1/(10*z)) = -1/(2*z) by field_simp <;> ring,
    show 10 * (-1/(10*z)) = -1/z by field_simp <;> ring]
  simp only [div_pow, mul_pow, show ∀ x : ℂ, (x^3)^24 = (x^24)^3 by intro x; ring]
  rw [eta_fricke_pow _ h10, eta_fricke_pow _ h5, eta_fricke_pow _ h2, eta_fricke_pow _ hz]
  generalize eta (2*z) = a at e2 ⊢
  generalize eta (5*z) = b at e5 ⊢
  generalize eta (10*z) = c at e10 ⊢
  generalize eta z = d at e1 ⊢
  field_simp <;> ring

private theorem coord71_h_imaginary_positive (y : ℝ) (hy : 0 < y) :
    ∃ a : ℝ, 0 < a ∧ quotient ModularForm.eta hRow (y * Complex.I) = (a : ℂ) := by
  obtain ⟨a, ha, ea⟩ := eta_imaginary_positive y hy
  obtain ⟨b, hb, eb⟩ := eta_imaginary_positive (2*y) (by positivity)
  obtain ⟨c, hc, ec⟩ := eta_imaginary_positive (5*y) (by positivity)
  obtain ⟨d, hd, ed⟩ := eta_imaginary_positive (10*y) (by positivity)
  refine ⟨a^3*c/(b*d^3), by positivity, ?_⟩
  push_cast at eb ec ed ⊢
  rw [h_formula, ← mul_assoc (2 : ℂ), ← mul_assoc (5 : ℂ), ← mul_assoc (10 : ℂ),
    ea, eb, ec, ed]

private theorem coord71_root
    (h : (quotient ModularForm.eta hRow (-1 / (10 * cmTau)))^24 *
      (quotient ModularForm.eta hRow cmTau)^24 = 20^24) :
    quotient ModularForm.eta hRow (-1 / (10 * cmTau)) =
      20 / quotient ModularForm.eta hRow cmTau := by
  have ht : cmTau = (cmTau.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [cmTau_re]
  have hs : -1 / (10 * cmTau) = ((cmTau.im / 3 : ℝ) : ℂ) * Complex.I := by
    rw [← cmTau_fricke]
    push_cast
    calc
      _ = (cmTau.im : ℂ) * Complex.I / 3 :=
        congrArg (fun z : ℂ => z / 3) ht
      _ = _ := by ring
  obtain ⟨a, ha, ea⟩ := coord71_h_imaginary_positive (cmTau.im / 3)
    (div_pos cmTau_im_pos (by norm_num))
  obtain ⟨b, hb, eb⟩ := coord71_h_imaginary_positive cmTau.im cmTau_im_pos
  rw [← hs] at ea
  rw [← ht] at eb
  rw [ea, eb, ← mul_pow] at h
  have hp : (a * b)^24 = (20 : ℝ)^24 := by exact_mod_cast h
  have he : a * b = 20 := by
    rcases lt_trichotomy (a * b) (20 : ℝ) with hlt | heq | hgt
    · exact False.elim ((pow_lt_pow_left₀ hlt (mul_pos ha hb).le
        (by decide : (24 : ℕ) ≠ 0)).ne hp)
    · exact heq
    · exact False.elim ((pow_lt_pow_left₀ hgt (by norm_num)
        (by decide : (24 : ℕ) ≠ 0)).ne hp.symm)
  rw [ea, eb]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hb.ne')).mpr
  exact_mod_cast he

theorem coord71_fricke_mul (z : ℂ) (hz : 0 < z.im) :
    quotient ModularForm.eta hRow z * quotient ModularForm.eta hRow (fracAct sunTen z) = 20 := by
  have hd : 0 < sunTen.det := by norm_num [sunTen, Matrix.det_fin_two]
  have e (x : ℂ) : fracAct sunTen x = -1 / (10*x) := by
    norm_num [fracAct,rowValue,sunTen]
  rw [mul_comm]
  apply (eq_div_iff (eta50_units_ne hz).1).mp
  refine coord71_rigid (quotient ModularForm.eta hRow ∘ fracAct sunTen)
    (fun w => 20 / quotient ModularForm.eta hRow w) ?_ ?_ ?_ cmTau_im_pos ?_ z hz
  · intro x hx
    have hw := positive_action sunTen x hd hx
    exact ⟨(eta50_units_ne hw.2).1, (eta50_quotient_diff hRow hw.2).comp x
      (act_derivative sunTen x hw.1).differentiableAt⟩
  · intro x hx
    exact ⟨div_ne_zero (by norm_num) (eta50_units_ne hx).1,
      (differentiableAt_const _).div (eta50_quotient_diff hRow hx) (eta50_units_ne hx).1⟩
  · intro x hx
    rw [Function.comp_apply, e, div_pow]
    exact (eq_div_iff (pow_ne_zero 24 (eta50_units_ne hx).1)).mpr (private_fricke_pow x hx)
  · rw [Function.comp_apply, e]
    exact coord71_root (private_fricke_pow cmTau cmTau_im_pos)

theorem coord71_fricke_const : ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, 0 < z.im →
    quotient ModularForm.eta hRow z * quotient ModularForm.eta hRow (fracAct sunTen z) = c :=
  ⟨20, by norm_num, coord71_fricke_mul⟩

end Q494.Modular
