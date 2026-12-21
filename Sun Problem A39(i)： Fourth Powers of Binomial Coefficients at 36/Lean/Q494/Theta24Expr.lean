import Q494.Theta24ExprBase

noncomputable section
namespace Q494.Modular
open Function

private theorem theta24_q_exp :
    Periodic.qParam 1 = fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * z) := by
  funext z
  unfold Periodic.qParam
  congr 1
  push_cast
  ring

theorem theta24_q_norm (z : ℂ) (hz : 0 < z.im) :
    ‖Periodic.qParam 1 z‖ < 1 := by
  rw [theta24_q_exp, Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, zero_sub]
  exact neg_neg_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hz)

private theorem theta24_q_deriv (z : ℂ) :
    HasDerivAt (Periodic.qParam 1)
      (Periodic.qParam 1 z * (2 * Real.pi * Complex.I)) z := by
  rw [theta24_q_exp]
  simpa only [mul_one] using
    ((hasDerivAt_id' z).const_mul (2 * Real.pi * Complex.I)).cexp

set_option maxHeartbeats 800000 in
theorem theta24Theta_expr (z : ℂ) (hz : 0 < z.im) :
    let q := Periodic.qParam 1 z
    sunTheta sunU z =
      (theta24A q * theta24B q - q * deriv theta24A q * theta24B q +
        theta24A q * (q * deriv theta24B q)) / (theta24A q * theta24B q) := by
  let q := Periodic.qParam 1 z
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖q‖ < 1 := theta24_q_norm z hz
  have ha : DifferentiableAt ℂ theta24A q :=
    (((Eta.etaEuler_analyticAt hn (m := 1) (by decide)).mul
      (Eta.etaEuler_analyticAt hn (m := 2) (by decide))).pow 2).differentiableAt
  have hb : DifferentiableAt ℂ theta24B q :=
    (((Eta.etaEuler_analyticAt hn (m := 5) (by decide)).mul
      (Eta.etaEuler_analyticAt hn (m := 10) (by decide))).pow 2).differentiableAt
  have hu : theta24A q / (q * theta24B q) ≠ 0 := by
    rw [← theta24U_expr]
    exact (sunU_regular z hz).1
  have hA : theta24A q ≠ 0 := by intro h; simp [h] at hu
  have hB : theta24B q ≠ 0 := by intro h; simp [h] at hu
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hd := (ha.hasDerivAt.div ((hasDerivAt_id' q).mul hb.hasDerivAt)
    (mul_ne_zero hq hB)).comp z (theta24_q_deriv z)
  have he : sunU = (theta24A / ((fun x : ℂ => x) * theta24B)) ∘
      Periodic.qParam 1 := funext theta24U_expr
  dsimp only
  unfold sunTheta
  rw [theta24U_expr z, he, hd.deriv]
  change -((((deriv theta24A q * (q * theta24B q) -
    theta24A q * (1 * theta24B q + q * deriv theta24B q)) /
    (q * theta24B q)^2) * (q * (2 * Real.pi * Complex.I))) /
    (theta24A q / (q * theta24B q))) / (2 * Real.pi * Complex.I) = _
  generalize (2 * Real.pi * Complex.I : ℂ) = c at hc ⊢
  dsimp only [q] at hq hA hB ⊢
  field_simp <;> ring

end Q494.Modular
