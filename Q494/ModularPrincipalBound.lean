import Q494.Defs

namespace Q494
open Filter Topology

theorem principal_bounded {α : Type*} {L : Filter α} {q f : α → ℂ} {F : ℂ → ℂ}
    (hq : Filter.Tendsto q L (𝓝 0)) (ha : AnalyticAt ℂ F 0)
    (he : ∀ᶠ z in L, f z = F (q z)) :
    Asymptotics.IsBigO L f (fun _ => (1 : ℂ)) := by
  have ht : Tendsto (fun z => F (q z)) L (𝓝 (F 0)) :=
    ha.continuousAt.tendsto.comp hq
  refine Asymptotics.IsBigO.of_bound (‖F 0‖ + 1) ?_
  filter_upwards [he, ht.norm.eventually (gt_mem_nhds (lt_add_one ‖F 0‖))] with z hez hz
  rw [hez, norm_one, mul_one]
  exact le_of_lt hz

end Q494
