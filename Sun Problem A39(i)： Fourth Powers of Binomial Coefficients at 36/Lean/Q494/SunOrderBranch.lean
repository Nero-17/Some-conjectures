import Mathlib

open Filter
open scoped Topology

theorem Q494.sun_order_branch {u : ℂ → ℂ} {z a : ℂ}
    (hu : AnalyticAt ℂ u z) (hn : u z ≠ 0) (hd : deriv u z ≠ 0)
    (ha : a ^ 2 = 25) (hx : u z + 6 + 25 / u z = 6 + 2 * a) :
    analyticOrderAt (fun w => u w + 6 + 25 / u w - (6 + 2 * a)) z = 2 := by
  have hz : u z = a := by
    field_simp [hn] at hx
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination hx + ha
  have h₁ := hu.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
  rw [hz] at h₁
  have hs : AnalyticAt ℂ (fun w => u w - a) z := hu.sub analyticAt_const
  have hi : AnalyticAt ℂ (fun w => (u w)⁻¹) z := hu.inv hn
  refine (analyticOrderAt_congr (g := ((fun w => u w - a) * (fun w => u w - a)) *
    (fun w => (u w)⁻¹)) ?_).trans ?_
  · filter_upwards [hu.continuousAt.eventually_ne hn] with w hw
    simp only [Pi.mul_apply]
    field_simp [hw]
    linear_combination -ha
  · rw [analyticOrderAt_mul (hs.mul hs) hi, analyticOrderAt_mul hs hs, h₁,
      hi.analyticOrderAt_eq_zero.mpr (inv_ne_zero hn)]
    norm_num
