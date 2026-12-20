import Q494.CuspRoots

namespace Q494

open Finset

theorem cusp_trace_root_mul {S : Type*} [CommRing S] {p : ℕ}
    {r P V D F H A E : S}
    (ha : A = r * E)
    (ht : P * (V ^ p * D) = F * V ^ p + r ^ 2 * H * A) :
    P * (V ^ p * D) = F * V ^ p + r ^ 3 * (H * E) := by
  rw [ht, ha]
  ring

theorem cusp_root_trace {p : ℕ} {z : ℂ} (hp : 1 < p)
    (hz : IsPrimitiveRoot z p) (a : ℕ → ℂ)
    {P V D F H pole : PowerSeries ℂ}
    (ht : P * (V ^ p * D) = F * V ^ p + (p : PowerSeries ℂ) ^ 2 * H *
      (∑ j ∈ range p, ((z ^ j)⁻¹ • pole +
        PowerSeries.mk (fun n => a n * (z ^ j) ^ n)))) :
    P * (V ^ p * D) = F * V ^ p + (p : PowerSeries ℂ) ^ 3 *
      (H * PowerSeries.mk (fun n => if p ∣ n then a (p * (n / p)) else 0)) := by
  refine cusp_trace_root_mul ?_ ht
  rw [sum_add_distrib, ← Finset.sum_smul, cusp_root_pole hp hz, zero_smul,
    zero_add, cusp_root_series hz, Algebra.smul_def, map_natCast]

end Q494
