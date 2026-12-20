import Q494.EtaQExpansion

namespace Q494.Eta
open Filter
open scoped Topology

theorem etaEuler_multipliable {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    Multipliable (fun i : ℕ => 1 - q ^ (m * (i + 1))) := by
  have hpow : ‖q ^ m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'
  simp_rw [pow_mul, sub_eq_add_neg]
  apply multipliable_one_add_of_summable (f := fun i : ℕ => -(q ^ m) ^ (i + 1))
  simpa only [norm_neg, norm_pow] using
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hpow)

theorem tendsto_etaEuler {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => ∏ i ∈ Finset.range n, (1 - q ^ (m * (i + 1))))
      atTop (𝓝 (etaEuler q m)) :=
  (etaEuler_multipliable hq hm).hasProd.tendsto_prod_nat

end Q494.Eta
