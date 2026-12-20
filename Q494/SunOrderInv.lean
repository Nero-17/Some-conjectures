import Mathlib

open Filter
open scoped Topology

theorem Q494.sun_order_inv {f : ℂ → ℂ} {z a : ℂ}
    (hf : AnalyticAt ℂ f z) (hfa : f z = a) (ha : a ≠ 0)
    (ho : analyticOrderAt (fun w => f w - a) z = 2) :
    AnalyticAt ℂ (fun w => 1 / f w) z ∧
    analyticOrderAt (fun w => 1 / f w - 1 / a) z = 2 := by
  have hn : f z ≠ 0 := hfa ▸ ha
  have hi : AnalyticAt ℂ (fun w => (f w)⁻¹) z := hf.inv hn
  refine ⟨by simpa only [one_div] using hi, ?_⟩
  have hs : AnalyticAt ℂ (fun w => f w - a) z := hf.sub analyticAt_const
  have hu : AnalyticAt ℂ (fun w => (-a⁻¹) * (f w)⁻¹) z :=
    analyticAt_const.mul hi
  have hnu : (-a⁻¹) * (f z)⁻¹ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)) (inv_ne_zero hn)
  refine (analyticOrderAt_congr (g := (fun w => f w - a) *
    (fun w => (-a⁻¹) * (f w)⁻¹)) ?_).trans ?_
  · filter_upwards [hf.continuousAt.eventually_ne hn] with w hw
    simp only [Pi.mul_apply]
    field_simp [hw, ha] <;> ring
  · rw [analyticOrderAt_mul hs hu, hu.analyticOrderAt_eq_zero.mpr hnu, ho, add_zero]
