import Q494.SchwarzActualTwo
import Q494.SchwarzActualFour
import Q494.SunOrderRoot

namespace Q494
open Filter Topology

theorem schwarz_actual_order (X : ℂ → ℂ) (z : ℂ) (hx : AnalyticAt ℂ X z)
    (h0 : X z = 0 → analyticOrderAt X z = 4)
    (hp : X z = 16 → analyticOrderAt (fun u => X u - 16) z = 2)
    (hm : X z = -4 → analyticOrderAt (fun u => X u - (-4)) z = 2)
    (hd : X z ≠ 0 → X z ≠ 16 → X z ≠ -4 → deriv X z ≠ 0) :
    AnalyticAt ℂ (schwarzActual X) z := by
  by_cases hz : X z = 0
  · obtain ⟨w,hw,hdw,ha,he⟩ := sun_order_root (n := 4) hx (by simpa using h0 hz) (by decide)
    exact schwarz_actual_four X w z hx ha hw hdw he
  have branch (a : ℂ) (ha : (a-16)*(a+4) = 0)
      (ho : analyticOrderAt (fun u => X u - a) z = 2) :
      AnalyticAt ℂ (schwarzActual X) z := by
    have han : AnalyticAt ℂ (fun u => X u - a) z := hx.sub analyticAt_const
    obtain ⟨w,hw,hdw,hwa,he⟩ := sun_order_root (n := 2) han (by simpa using ho) (by decide)
    apply schwarz_actual_two X w z a hx hwa hw hdw ha
    filter_upwards [he] with u hu
    exact (sub_eq_iff_eq_add.mp hu).trans (add_comm _ _)
  by_cases h1 : X z = 16
  · exact branch 16 (by norm_num) (hp h1)
  by_cases h2 : X z = -4
  · exact branch (-4) (by norm_num) (hm h2)
  have hn : X z + 4 ≠ 0 := by
    simpa only [sub_neg_eq_add] using (sub_ne_zero.mpr h2)
  exact schwarz_actual_ordinary X z hx hz
    (mul_ne_zero (sub_ne_zero.mpr h1) hn) (hd hz h1 h2)

end Q494
