import Mathlib

namespace Q494

open PowerSeries

theorem cusp_factorial_unit {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    IsUnit (k.factorial : ZMod (p ^ 2)) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  apply Nat.Coprime.pow_right
  exact (hp.coprime_iff_not_dvd.mpr
    (fun h => hk.not_ge ((hp.dvd_factorial).mp h))).symm

theorem cusp_exp_trunc {p : ℕ} (hp : p.Prime) (U : PowerSeries (ZMod (p ^ 2))) :
    (∑ k ∈ Finset.range p, (-(p : PowerSeries (ZMod (p ^ 2))) * U) ^ k *
      C ((k.factorial : ZMod (p ^ 2))⁻¹)) = 1 - (p : PowerSeries (ZMod (p ^ 2))) * U := by
  have hs : (p : PowerSeries (ZMod (p ^ 2))) ^ 2 = 0 := by
    rw [← map_natCast (PowerSeries.C (R := ZMod (p ^ 2))) p, ← map_pow,
      ← Nat.cast_pow, ZMod.natCast_self, map_zero]
  have hz : (-(p : PowerSeries (ZMod (p ^ 2))) * U) ^ 2 = 0 := by
    rw [mul_pow, neg_sq, hs, zero_mul]
  have hsub : Finset.range 2 ⊆ Finset.range p := Finset.range_mono hp.two_le
  trans ∑ k ∈ Finset.range 2, (-(p : PowerSeries (ZMod (p ^ 2))) * U) ^ k *
      C ((k.factorial : ZMod (p ^ 2))⁻¹)
  · symm
    apply Finset.sum_subset hsub
    intro k _ hk
    have hle : 2 ≤ k := le_of_not_gt (mt Finset.mem_range.mpr hk)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add, hz, zero_mul, zero_mul]
  simp [Finset.sum_range_succ, Nat.factorial, sub_eq_add_neg]

end Q494

