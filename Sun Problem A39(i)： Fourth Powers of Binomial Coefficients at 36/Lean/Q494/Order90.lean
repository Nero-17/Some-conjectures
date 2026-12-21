import Q494.Eta50Order

namespace Q494.Modular
open Q494.Eta Filter Topology

variable {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}

theorem sunU_order_four (h : RouseWebb ModularForm.eta ord)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z = 0) :
    analyticOrderAt (fun w => sunU w - sunU z) z = 4 := by
  have hu := sunU_analytic hz
  have hn := (sunU_regular z hz).1
  have hd : sunU z - 25 / sunU z ≠ 0 := by
    intro he
    apply sun_factor_ne hz (by rw [hx]; norm_num) (by rw [hx]; norm_num)
    rw [sunFactor, he, mul_zero]
  have ha : AnalyticAt ℂ (fun w => sunU w - sunU z) z := hu.sub analyticAt_const
  have hb : AnalyticAt ℂ (fun w => (sunU w - 25 / sunU z) / sunU w) z :=
    (hu.sub analyticAt_const).div hu hn
  have he : actualX =ᶠ[𝓝 z] (fun w => sunU w - sunU z) *
      (fun w => (sunU w - 25 / sunU z) / sunU w) := by
    filter_upwards [hu.continuousAt.eventually_ne hn] with w hw
    rw [← sub_zero (actualX w), ← hx]
    change sunU w + 6 + 25 / sunU w - (sunU z + 6 + 25 / sunU z) =
      (sunU w - sunU z) * ((sunU w - 25 / sunU z) / sunU w)
    field_simp [hw, hn] <;> ring
  have ho := (sun_order_zero h hz hx).1
  rw [analyticOrderAt_congr he, analyticOrderAt_mul ha hb,
    hb.analyticOrderAt_eq_zero.mpr (div_ne_zero hd hn), add_zero] at ho
  exact ho

/-- Divide the zero order of the reciprocal by the ramification index of X. -/
theorem sunH_quotient_pole (h : RouseWebb ModularForm.eta ord)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z = 0) :
    analyticOrderAt (fun w => 1 / sunH sunU w) z = 1 ∧
    analyticOrderAt actualX z = 4 ∧
    ((analyticOrderAt (fun w => 1 / sunH sunU w) z).toNat : ℚ) /
      (analyticOrderAt actualX z).toNat = 1 / 4 := by
  have hi : (fun w => 1 / sunH sunU w) = sunInvH :=
    funext fun w => (sunInvH_eq w).symm
  rw [hi, sunInvH_simple_zero h hz hx, (sun_order_zero h hz hx).1]
  norm_num

end Q494.Modular
