import SunLi

namespace Sun

theorem li_double_integral_eq_single {x n : ℝ} (hx : 2 ≤ x) (hn : 0 < n) :
    (∫ u in (0 : ℝ)..n, ∫ v in (0 : ℝ)..n,
      1 / ((x + u + v) * Real.log (x + u + v) ^ 2)) =
    ∫ u in (0 : ℝ)..n, (1 / Real.log (x + u) - 1 / Real.log (x + u + n)) := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hn.le] at hu
  have hxu : 2 ≤ x + u := hx.trans (le_add_of_nonneg_right hu.1)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := n)
    (f := fun v : ℝ => -(1 / Real.log (x + u + v)))
    (f' := fun v : ℝ => 1 / ((x + u + v) * Real.log (x + u + v) ^ 2))
    ?_ ?_).trans ?_
  · intro v hv
    rw [Set.uIcc_of_le hn.le] at hv
    have ht : 2 ≤ x + u + v := hxu.trans (le_add_of_nonneg_right hv.1)
    have hd : HasDerivAt (fun w : ℝ => x + u + w) 1 v :=
      (hasDerivAt_id' v).const_add (x + u)
    simpa only [Function.comp_def, mul_one, neg_neg] using
      (invlog_deriv ht).neg.comp v hd
  · apply ContinuousOn.intervalIntegrable_of_Icc hn.le
    intro v hv
    have ht : 2 ≤ x + u + v := hxu.trans (le_add_of_nonneg_right hv.1)
    have hpos : 0 < x + u + v := by linarith
    have hlog : 0 < Real.log (x + u + v) := Real.log_pos (by linarith)
    have hc : ContinuousAt (fun w : ℝ => x + u + w) v :=
      continuousAt_const.add continuousAt_id
    exact (continuousAt_const.div (hc.mul ((hc.log hpos.ne').pow 2))
      (mul_ne_zero hpos.ne' (pow_ne_zero 2 hlog.ne'))).continuousWithinAt
  · rw [add_zero]
    ring

theorem li_single_integral_eq_diff {x n : ℝ} (hx : 2 ≤ x) (hn : 0 < n) :
    (∫ u in (0 : ℝ)..n, (1 / Real.log (x + u) - 1 / Real.log (x + u + n))) =
      2 * Erdos768.li2 (x + n) - Erdos768.li2 x - Erdos768.li2 (x + 2 * n) := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := n)
    (f := fun u : ℝ => Erdos768.li2 (x + u) - Erdos768.li2 (x + u + n))
    (f' := fun u : ℝ => 1 / Real.log (x + u) - 1 / Real.log (x + u + n))
    ?_ ?_).trans ?_
  · intro u hu
    rw [Set.uIcc_of_le hn.le] at hu
    have ht : 2 ≤ x + u := hx.trans (le_add_of_nonneg_right hu.1)
    have htn : 2 ≤ x + u + n := ht.trans (le_add_of_nonneg_right hn.le)
    have hd : HasDerivAt (fun w : ℝ => x + w) 1 u := (hasDerivAt_id' u).const_add x
    simpa only [Function.comp_def, mul_one] using
      ((li2_deriv ht).comp u hd).sub ((li2_deriv htn).comp u (hd.add_const n))
  · apply ContinuousOn.intervalIntegrable_of_Icc hn.le
    intro u hu
    have ht : 2 ≤ x + u := hx.trans (le_add_of_nonneg_right hu.1)
    have htn : 2 ≤ x + u + n := ht.trans (le_add_of_nonneg_right hn.le)
    have hc : ContinuousAt (fun w : ℝ => x + w) u := continuousAt_const.add continuousAt_id
    have hc₁ : ContinuousAt (fun w : ℝ => (x + w + n) ) u := hc.add continuousAt_const
    exact (((invlog_deriv ht).continuousAt.comp (f := fun w : ℝ => x + w) hc).sub
      ((invlog_deriv htn).continuousAt.comp (f := fun w : ℝ => x + w + n) hc₁)).continuousWithinAt
  · rw [add_zero, show x + n + n = x + 2 * n by ring]
    ring

end Sun

