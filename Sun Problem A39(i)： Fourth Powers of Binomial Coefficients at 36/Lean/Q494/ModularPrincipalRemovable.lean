import Q494.Defs

namespace Q494
open Filter Topology

theorem principal_removable {F : ℂ → ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F z)
    (hb : Asymptotics.IsBigO (𝓝[≠] (0 : ℂ)) F (fun _ => (1 : ℂ))) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ F =ᶠ[𝓝[≠] (0 : ℂ)] G := by
  classical
  obtain ⟨C, hC⟩ := hb.bound
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ C := by
    filter_upwards [hd, hC] with z hz hcz
    exact ⟨hz, by simpa only [norm_one, mul_one] using hcz⟩
  obtain ⟨s, hs, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  have hd' : DifferentiableOn ℂ F (s \ {0}) :=
    fun _ hz => (hsub hz).1.differentiableWithinAt
  have hb' : BddAbove ((norm ∘ F) '' (s \ {0})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2
  have hu := Complex.differentiableOn_update_limUnder_of_bddAbove hs hd' hb'
  refine ⟨_, hu.analyticAt hs, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (Function.update_of_ne (show z ≠ 0 from hz) _ _).symm

end Q494
