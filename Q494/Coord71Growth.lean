import Q494.SunDelta
import Q494.SunRigidity
import Q494.Eta50Analytic
import Q494.EtaJoin

namespace Q494.Modular
open ModularForm Q494.Eta Filter Topology UpperHalfPlane

private theorem coord71_rigid (f g : ℂ → ℂ)
    (hf : ∀ z : ℂ, 0 < z.im → f z ≠ 0 ∧ DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, 0 < z.im → g z ≠ 0 ∧ DifferentiableAt ℂ g z)
    (hp : ∀ z : ℂ, 0 < z.im → f z ^ 24 = g z ^ 24) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → f z = c * g z := by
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
  obtain ⟨c,hc0,hc⟩ := (logDeriv_eqOn_iff df dg isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun w hw => (hg w hw).1) (fun w hw => (hf w hw).1)).mp hlog
  exact ⟨c, hc0, fun z hz => hc (show z ∈ upperHalfPlaneSet from hz)⟩

private theorem coord71_power_algebra (x y v w r : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hr : r ≠ 0) :
    x ^ 3 * v / (y * w ^ 3) *
      (((2 * r)^12 * y)^3 * ((2 * r)^12 * w) /
        (r^12 * x * (r^12 * v)^3)) =
      4 ^ 24 * (x * y / (v * w)) ^ 2 := by
  field_simp
  <;> ring

set_option maxHeartbeats 1600000 in
theorem coord71_two_power (z : ℂ) (hz : 0 < z.im) :
    (quotient eta hRow z * quotient eta hRow (fracAct sunTwo z))^24 =
      (4 * sunU z)^24 := by
  have h2 : 0 < (2*z).im := by simp [Complex.mul_im]; positivity
  have h5 : 0 < (5*z).im := by simp [Complex.mul_im]; positivity
  have h10 : 0 < (10*z).im := by simp [Complex.mul_im]; positivity
  have hd : 10*z-4 ≠ 0 := by
    simpa [sunTwo,rowValue,sub_eq_add_neg] using
      (positive_action sunTwo z (by norm_num [sunTwo,Matrix.det_fin_two]) hz).1
  have he : 5*z-2 ≠ 0 := by
    intro e
    apply hd
    linear_combination 2 * e
  have a := sun_delta !![1,-1;5,-4] (by norm_num [Matrix.det_fin_two]) _ h2
  have b := sun_delta !![2,-1;5,-2] (by norm_num [Matrix.det_fin_two]) _ hz
  have c := sun_delta !![1,-5;1,-4] (by norm_num [Matrix.det_fin_two]) _ h10
  have d := sun_delta !![2,-5;1,-2] (by norm_num [Matrix.det_fin_two]) _ h5
  have e1 : fracAct !![1,-1;5,-4] (2*z) = fracAct sunTwo z := by
    norm_num [fracAct,rowValue,sunTwo]; ring_nf
  have e2 : fracAct !![2,-1;5,-2] z = 2 * fracAct sunTwo z := by
    norm_num [fracAct,rowValue,sunTwo,← sub_eq_add_neg]
    rw [show (10:ℂ)*z-4 = 2*(5*z-2) by ring]
    field_simp <;> ring
  have e5 : fracAct !![1,-5;1,-4] (10*z) = 5 * fracAct sunTwo z := by
    norm_num [fracAct,rowValue,sunTwo]
    ring
  have e10 : fracAct !![2,-5;1,-2] (5*z) = 10 * fracAct sunTwo z := by
    norm_num [fracAct,rowValue,sunTwo,← sub_eq_add_neg]
    rw [show (10:ℂ)*z-4 = 2*(5*z-2) by ring]
    field_simp <;> ring
  rw [e1,show rowValue !![1,-1;5,-4] 1 (2*z) = 10*z-4 by norm_num [rowValue]; ring] at a
  rw [e2,show rowValue !![2,-1;5,-2] 1 z = 5*z-2 by norm_num [rowValue] <;> ring] at b
  rw [e5,show rowValue !![1,-5;1,-4] 1 (10*z) = 10*z-4 by norm_num [rowValue] <;> ring] at c
  rw [e10,show rowValue !![2,-5;1,-2] 1 (5*z) = 5*z-2 by norm_num [rowValue] <;> ring] at d
  have pc (x : ℂ) : (x ^ 3) ^ 24 = (x ^ 24) ^ 3 := by ring
  have ps (x : ℂ) : (x ^ 2) ^ 24 = (x ^ 24) ^ 2 := by ring
  unfold sunU
  rw [h_formula, h_formula, u_formula]
  simp only [mul_pow, div_pow, pc, ps, a, b, c, d]
  rw [show 10*z-4 = 2*(5*z-2) by ring]
  simpa only [mul_pow, div_pow] using
    coord71_power_algebra _ _ _ _ _ (pow_ne_zero 24 (eta_ne_zero hz))
      (pow_ne_zero 24 (eta_ne_zero h2)) (pow_ne_zero 24 (eta_ne_zero h5))
      (pow_ne_zero 24 (eta_ne_zero h10)) he

theorem coord71_two_constant :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, 0 < z.im →
      quotient eta hRow z * quotient eta hRow (fracAct sunTwo z) = c * sunU z := by
  have hf (z : ℂ) (hz : 0 < z.im) :
      quotient eta hRow z ≠ 0 ∧ DifferentiableAt ℂ (quotient eta hRow) z :=
    ⟨quotient_ne_zero (fun _ hw => eta_ne_zero hw) hRow z hz, eta50_quotient_diff hRow hz⟩
  have hd : 0 < sunTwo.det := by norm_num [sunTwo, Matrix.det_fin_two]
  have hprod (z : ℂ) (hz : 0 < z.im) :
      quotient eta hRow z * quotient eta hRow (fracAct sunTwo z) ≠ 0 ∧
      DifferentiableAt ℂ (fun w => quotient eta hRow w *
        quotient eta hRow (fracAct sunTwo w)) z := by
    have h := positive_action sunTwo z hd hz
    have h' := hf _ h.2
    exact ⟨mul_ne_zero (hf z hz).1 h'.1,
      (hf z hz).2.mul (h'.2.comp z (act_derivative sunTwo z h.1).differentiableAt)⟩
  have hg (z : ℂ) (hz : 0 < z.im) :
      4 * sunU z ≠ 0 ∧ DifferentiableAt ℂ (fun w => 4 * sunU w) z :=
    ⟨mul_ne_zero (by norm_num) (sunU_regular z hz).1, (sunU_regular z hz).2.const_mul 4⟩
  obtain ⟨c, hc, he⟩ := coord71_rigid
    (fun w => quotient eta hRow w * quotient eta hRow (fracAct sunTwo w))
    (fun w => 4 * sunU w) hprod hg coord71_two_power
  refine ⟨c * 4, mul_ne_zero hc (by norm_num), fun z hz => ?_⟩
  rw [mul_assoc]
  exact he z hz

end Q494.Modular
