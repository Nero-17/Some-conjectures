import Q494.SunCosets

namespace Q494.Modular
open Filter Topology UpperHalfPlane

theorem sun_rigid (f g : ℂ → ℂ)
    (hf : ∀ z : ℂ, 0 < z.im → f z ≠ 0 ∧ DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, 0 < z.im → g z ≠ 0 ∧ DifferentiableAt ℂ g z)
    (hp : ∀ z : ℂ, 0 < z.im → f z ^ 12 = g z ^ 12)
    {a : ℂ} (ha : 0 < a.im) (he : f a = g a) (z : ℂ) (hz : 0 < z.im) :
    f z = g z := by
  have hlog : Set.EqOn (logDeriv f) (logDeriv g) upperHalfPlaneSet := by
    intro w hw
    have ev : (fun x => f x ^ 12) =ᶠ[𝓝 w] (fun x => g x ^ 12) :=
      (show ∀ᶠ x in 𝓝 w, x ∈ upperHalfPlaneSet from isOpen_upperHalfPlaneSet.mem_nhds hw).mono (fun x hx => hp x hx)
    have e : logDeriv (fun x => f x ^ 12) w = logDeriv (fun x => g x ^ 12) w := by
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

theorem sunU_comp_reg (M : IntMat) (hd : 0 < M.det) (z : ℂ) (hz : 0 < z.im) :
    (sunU ∘ fracAct M) z ≠ 0 ∧ DifferentiableAt ℂ (sunU ∘ fracAct M) z := by
  have hw := positive_action M z hd hz
  have hr := sunU_regular _ hw.2
  exact ⟨hr.1,hr.2.comp z (act_derivative M z hw.1).differentiableAt⟩

theorem sunU_two_of_power
    (hp : ∀ z : ℂ, 0 < z.im → sunU (fracAct sunTwo z)^12 = sunU z^12)
    (z : ℂ) (hz : 0 < z.im) : sunU (fracAct sunTwo z) = sunU z := by
  let a := (3 + Complex.I) / 10
  have ha : 0 < a.im := by norm_num [a,Complex.div_im]
  have hd : 0 < sunTwo.det := by norm_num [sunTwo, Matrix.det_fin_two]
  have e : fracAct sunTwo a = a := by
    apply (div_eq_iff (positive_action sunTwo a hd ha).1).mpr
    norm_num [rowValue,sunTwo,a]
    linear_combination -1 / 10 * Complex.I_sq
  exact sun_rigid _ _ (sunU_comp_reg sunTwo hd) sunU_regular hp ha (congrArg sunU e) z hz

end Q494.Modular

