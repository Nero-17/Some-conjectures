import Q494.Defs

namespace Q494
open Filter Topology

theorem principal_divide (F : ℂ → ℂ) (ha : AnalyticAt ℂ F 0) (h0 : F 0 = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), F z = z * G z := by
  obtain ⟨p, hp⟩ := ha
  refine ⟨dslope F 0, ⟨p.fslope, ?_⟩, Eventually.of_forall fun z => ?_⟩
  · exact hp.has_fpower_series_iterate_dslope_fslope 1
  · by_cases hz : z = 0
    · simp [hz, h0]
    · rw [dslope_of_ne _ hz, slope_def_field, h0, sub_zero, sub_zero]
      field_simp

end Q494
