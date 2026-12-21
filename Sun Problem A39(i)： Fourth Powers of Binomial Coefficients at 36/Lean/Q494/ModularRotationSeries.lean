import Q494.ModularRegular

namespace Q494.Modular
open PowerSeries

noncomputable def rotationSeries (p : ℕ) (a : PowerSeries ℤ) : PowerSeries ℤ :=
  X^(p-1) * (1 + X * a)

theorem rotationSeries_eq {p : ℕ} {ζ : ℂ} (hp : 1 < p)
    (hz : IsPrimitiveRoot ζ p) (a : PowerSeries ℤ) (j : ℕ) :
    PowerSeries.mk (fun n => ((coeff n (rotationSeries p a) : ℤ) : ℂ) * (ζ^j)^n) =
      regularRotation p ζ a j := by
  have hpow : (ζ^j)^p = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hinv : (ζ^j)^(p-1) = (ζ^j)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), hpow]
  ext n
  rw [coeff_mk, rotationSeries, regularRotation, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hn : p - 1 ≤ n
  · rw [if_pos hn, if_pos hn]
    cases he : n - (p - 1) with
    | zero =>
      have en : n = p - 1 := by omega
      rw [en, hinv]
      simp
    | succ k =>
      have en : n = p + k := by omega
      rw [en, pow_add, hpow, one_mul]
      simp [coeff_one]
  · rw [if_neg hn, if_neg hn, Int.cast_zero, zero_mul]

end Q494.Modular
