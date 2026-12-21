import Q494.EtaXBridge

namespace Q494.Eta.XCert

open Filter Topology

variable {R S : Type*} [CommRing R] [CommRing S]
  [TopologicalSpace R] [TopologicalSpace S] [T2Space S]

theorem map_euler_limit (π : R →+* S) (hπ : Continuous π)
    (q E : R) (hq : (π q)^13 = 0) (m : ℕ)
    (hE : Tendsto (fun n : ℕ =>
      ∏ i ∈ Finset.range n, (1 - q ^ (m * (i + 1)))) atTop (𝓝 E)) :
    π E = eulerValue (π q) m := by
  apply tendsto_nhds_unique ((hπ.tendsto E).comp hE)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (12 : ℕ)] with n hn
  simp only [Function.comp_apply, map_prod, map_sub, map_one, map_pow, eulerValue]
  by_cases hm : m = 0
  · have hz (k : ℕ) (hk : 0 < k) :
        (∏ i ∈ Finset.range k, (1 - (π q) ^ (m * (i + 1)))) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp [hm])
    rw [hz 12 (by decide), hz n (by omega)]
  · rw [← evalInt_euler (π q) hq m n, stable (m := m) (by omega) hn,
      evalInt_euler (π q) hq m 12]

end Q494.Eta.XCert
