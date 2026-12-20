import Q494.Trace50Points
import Q494.SchwarzActualTwo

namespace Q494
open Filter Topology

theorem schwarz56_branch_value (X w : ℂ → ℂ) (z a : ℂ) (Q : Polynomial ℂ)
    (hx : AnalyticAt ℂ X z) (hw : AnalyticAt ℂ w z) (h0 : w z = 0)
    (hd : deriv w z ≠ 0) (ha : (a-16)*(a+4) = 0)
    (hc : ∀ᶠ u in 𝓝 z, X u = a+w u^2)
    (he : ∀ᶠ u in 𝓝[≠] z, schwarzActual X u = Q.eval (X u)) :
    Q.eval a = a^2 * (2*a-12)^2 * (3/8) := by
  have hz : X z = a := by rw [hc.self_of_nhds, h0]; ring
  have hn : a ≠ 0 := by
    intro h
    rw [h] at ha
    norm_num at ha
  have hs := schwarz_actual_two X w z a hx hw h0 hd ha hc
  have hq : ContinuousAt (fun u => Q.eval (X u)) z :=
    Q.continuous.continuousAt.comp hx.continuousAt
  have hv : schwarzActual X z = Q.eval (X z) :=
    tendsto_nhds_unique
      ((hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
      (hq.tendsto.mono_left nhdsWithin_le_nhds)
  rw [schwarzActual, hz, if_neg hn, if_pos ha] at hv
  exact hv.symm

end Q494
