import RequestProject.PNT

open Filter Asymptotics Real

namespace Sun

theorem pi_li2_power :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop,
      |(Nat.primeCounting ⌊y⌋₊ : ℝ) - Erdos768.li2 y| ≤ C * (y / Real.log y ^ 6) := by
  obtain ⟨c, hc, hpnt⟩ := Erdos768.pnt_li_error
  obtain ⟨C, hC, hbound⟩ := hpnt.exists_pos
  refine ⟨C, hC, ?_⟩
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).def
    (show 0 < c / 6 by positivity)
  filter_upwards [hbound.bound, Real.tendsto_log_atTop.eventually hsmall,
    eventually_gt_atTop (1 : ℝ)] with y herror hlog hy
  have hy₀ : 0 < y := zero_lt_one.trans hy
  have hly : 0 < Real.log y := Real.log_pos hy
  change ‖Real.log (Real.log y)‖ ≤ c / 6 * ‖Real.log y ^ (1 / 10 : ℝ)‖ at hlog
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hly.le _), Real.norm_eq_abs] at hlog
  have hpow : Real.log y ^ 6 ≤ Real.exp (c * Real.log y ^ (1 / 10 : ℝ)) := by
    apply (Real.log_le_iff_le_exp (pow_pos hly 6)).mp
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith only [(le_abs_self _).trans hlog]
  change ‖(Nat.primeCounting ⌊y⌋₊ : ℝ) - Erdos768.li2 y‖ ≤
    C * ‖y * Real.exp (-c * Real.log y ^ (1 / 10 : ℝ))‖ at herror
  rw [Real.norm_of_nonneg (mul_nonneg hy₀.le (Real.exp_pos _).le), Real.norm_eq_abs] at herror
  refine herror.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hy₀.le (pow_pos hly 6) hpow

end Sun
