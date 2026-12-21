import Q494.Jet56Deriv
import Q494.SchwarzQJet

namespace Q494
open Filter Topology

theorem jet56_shift {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
    (hz : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (S : PowerSeries ℂ)
    (hs : (f ∘ z, S) ∈ ParamGerm.ring l z) :
    (schwarzShift f ∘ z, schwarzEuler S - S) ∈ ParamGerm.ring l z ∧
      AnalyticAt ℂ (schwarzShift f) 0 := by
  exact ⟨(ParamGerm.ring l z).sub_mem (jet56_euler hz hn f hf S hs) hs,
    schwarzShift_analytic hf⟩

end Q494
