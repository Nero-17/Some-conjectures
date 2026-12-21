import Q494.SunEta

namespace Q494.Modular
open Q494.Eta

theorem eta50_quotient_diff (r : Row) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (quotient ModularForm.eta r) z := by
  have he (m : ℕ) (hm : 0 < m) (n : ℤ) :
      DifferentiableAt ℂ (fun w => ModularForm.eta ((m : ℂ)*w) ^ n) z := by
    have hp : 0 < ((m : ℂ)*z).im := by
      simpa using mul_pos (show (0 : ℝ) < m by exact_mod_cast hm) hz
    have hd : DifferentiableAt ℂ (fun w => ModularForm.eta ((m : ℂ)*w)) z :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp z
        ((hasDerivAt_id' z).differentiableAt.const_mul (m : ℂ))
    cases n with
    | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hd.pow k
    | negSucc k =>
      simpa only [zpow_negSucc] using
        (hd.pow (k+1)).inv (pow_ne_zero _ (ModularForm.eta_ne_zero hp))
  have h := (((he 1 (by decide) r.a).mul (he 2 (by decide) r.b)).mul
    (he 5 (by decide) r.c)).mul (he 10 (by decide) r.d)
  norm_num [quotient] at h ⊢
  exact h

theorem eta50_quotient_analytic (r : Row) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (quotient ModularForm.eta r) z := by
  have hd : DifferentiableOn ℂ (quotient ModularForm.eta r) {w : ℂ | 0 < w.im} :=
    fun _ hw => (eta50_quotient_diff r hw).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)

theorem eta50_h_analytic {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (quotient ModularForm.eta hRow) z :=
  eta50_quotient_analytic hRow hz

theorem eta50_u_analytic {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ sunU z :=
  eta50_quotient_analytic uRow hz

end Q494.Modular
