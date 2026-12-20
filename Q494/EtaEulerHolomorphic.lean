import Q494.EtaEulerAnalytic

namespace Q494.Eta
open Set Filter
open scoped Topology

theorem etaEuler_locallyUniform {m : ℕ} (hm : 0 < m) :
    MultipliableLocallyUniformlyOn
      (fun (n : ℕ) (q : ℂ) => 1 - q ^ (m * (n + 1))) (Metric.ball 0 1) := by
  use fun q => ∏' n : ℕ, (1 - q ^ (m * (n + 1)))
  simp_rw [sub_eq_add_neg, pow_mul]
  apply hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball
  intro K hK hcK
  by_cases hN : K.Nonempty
  · have hc : ContinuousOn (fun q : ℂ => ‖q ^ m‖) K := by fun_prop
    obtain ⟨z, hz, _, HB⟩ := hcK.exists_sSup_image_eq_and_ge hN hc
    have hz' : ‖z‖ < 1 := by simpa using hK hz
    have hzm : ‖z ^ m‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz' hm.ne'
    have hs : Summable (fun n : ℕ => ‖z ^ m‖ ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hzm)
    apply hs.hasProdUniformlyOn_nat_one_add hcK
    · filter_upwards with n x hx
      rw [norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (HB x hx) _
    · fun_prop
  · rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
    simpa [not_nonempty_iff_eq_empty.mp hN] using tendstoUniformlyOn_empty

theorem etaEuler_differentiableOn {m : ℕ} (hm : 0 < m) :
    DifferentiableOn ℂ (fun q => etaEuler q m) (Metric.ball 0 1) := by
  unfold etaEuler
  apply (etaEuler_locallyUniform hm).hasProdLocallyUniformlyOn.differentiableOn
    _ Metric.isOpen_ball
  filter_upwards with b
  simpa [Finset.prod_fn] using DifferentiableOn.finset_prod (by fun_prop)

theorem etaEuler_analyticAt {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    AnalyticAt ℂ (fun z => etaEuler z m) q :=
  (etaEuler_differentiableOn hm).analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using hq))

theorem etaEuler_analyticAt_zero {m : ℕ} (hm : 0 < m) :
    AnalyticAt ℂ (fun z => etaEuler z m) 0 :=
  etaEuler_analyticAt (by simp) hm

end Q494.Eta
