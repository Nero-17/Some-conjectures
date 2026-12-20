import RequestProject.PNT

open Filter Asymptotics

namespace Sun

theorem pi_asymptotic :
    (fun y : ℝ => (Nat.primeCounting ⌊y⌋₊ : ℝ)) ~[atTop]
      (fun y : ℝ => y / Real.log y) := by
  obtain ⟨c, hc, herror⟩ := Erdos768.theta_sub_id_isBigO
  have hdecay :
      (fun y : ℝ => Real.exp (-c * Real.log y ^ ((1 : ℝ) / 10))) =o[atTop]
        (fun _ : ℝ => (1 : ℝ)) := by
    rw [isLittleO_const_iff one_ne_zero]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).mpr
        ((tendsto_rpow_atTop (show 0 < (1 : ℝ) / 10 by norm_num)).comp
          Real.tendsto_log_atTop))
  have htheta : Chebyshev.theta ~[atTop] (fun y : ℝ => y) := by
    change (fun y : ℝ => Chebyshev.theta y - y) =o[atTop] (fun y : ℝ => y)
    refine herror.trans_isLittleO ?_
    simpa only [mul_one] using
      (isBigO_refl (fun y : ℝ => y) atTop).mul_isLittleO hdecay
  have hmain : (fun y : ℝ => Chebyshev.theta y / Real.log y) ~[atTop]
      (fun y : ℝ => y / Real.log y) :=
    htheta.div (show Real.log ~[atTop] Real.log from IsEquivalent.refl)
  refine (hmain.add_isLittleO Chebyshev.integral_theta_div_log_sq_isLittleO).congr_left ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
  exact (Chebyshev.primeCounting_eq_theta_div_log_add_integral hy).symm

end Sun
