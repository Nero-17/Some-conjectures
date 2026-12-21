import Q494.EtaJetRing

namespace Q494.Eta
open Filter Topology

theorem jetMap_of_eventuallyEq {a b : analyticRing}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), evalPoint z a = evalPoint z b) :
    jetMap a = jetMap b := by
  let f : ℂ → ℂ := fun z => (evalPoint z a - evalPoint z b) / z ^ 13
  have hf : f =ᶠ[𝓝 (0 : ℂ)] (fun _ => (0 : ℂ)) := by
    filter_upwards [h] with z hz
    simp [f, hz]
  have hc : ContinuousAt f 0 := by
    exact (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0).congr hf.symm
  let r : analyticRing := ⟨f, hc⟩
  have he : a - b = coord ^ 13 * r := by
    apply Subtype.ext
    funext z
    change evalPoint z (a - b) = evalPoint z (coord ^ 13 * r)
    rw [map_sub, map_mul, map_pow, evalPoint_coord]
    change evalPoint z a - evalPoint z b = z ^ 13 * f z
    by_cases hz : z = 0
    · subst z
      simp [h.self_of_nhds]
    · unfold f
      field_simp
  rw [← sub_eq_zero, ← map_sub, he, map_mul, map_pow, jetMap_hz, zero_mul]

end Q494.Eta
