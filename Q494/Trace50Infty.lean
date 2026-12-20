import Q494.SchwarzActualFour
import Q494.SunOrderRoot

namespace Q494
open Filter Topology

theorem trace50_infty (X : ℂ → ℂ) (z : ℂ) (Q : Polynomial ℂ)
    (hz : X z = 0) (he : schwarzActual X z = Q.eval (X z)) :
    Q.eval 0 = 1920 := by
  rw [hz, schwarzActual, if_pos hz] at he
  exact he.symm

theorem trace50_infty_order (X : ℂ → ℂ) (z : ℂ) (Q : Polynomial ℂ)
    (hx : AnalyticAt ℂ X z) (ho : analyticOrderAt X z = 4)
    (he : ∀ᶠ u in 𝓝[≠] z, schwarzActual X u = Q.eval (X u)) :
    Q.eval 0 = 1920 := by
  obtain ⟨w,hw,hdw,ha,hwX⟩ :=
    sun_order_root (n := 4) hx (by simpa using ho) (by decide)
  have hz : X z = 0 := by rw [hwX.self_of_nhds, hw]; norm_num
  have hs := schwarz_actual_four X w z hx ha hw hdw hwX
  have hq : ContinuousAt (fun u => Q.eval (X u)) z :=
    Q.continuous.continuousAt.comp hx.continuousAt
  apply trace50_infty X z Q hz
  exact tendsto_nhds_unique
    ((hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (hq.tendsto.mono_left nhdsWithin_le_nhds)

end Q494
