import Q494.Digit
import Q494.DigitSeriesDefs

namespace Q494

open PowerSeries

theorem digit_product_coeff {R : Type*} [CommRing R] (p m n : ℕ)
    (hn : n < p) (f g : ℕ → R) :
    coeff (m*p+n) (digitPrefix p f * digitSparse p g) = f n * g m := by
  have hp : 0 < p := by omega
  rw [coeff_mul, Finset.sum_eq_single (n,m*p)]
  · simp [digitPrefix, digitSparse, hn, Nat.mul_div_cancel _ hp]
  · rintro ⟨a,b⟩ hab hne
    have he : a + b = m*p+n := Finset.mem_antidiagonal.mp hab
    simp only [digitPrefix, digitSparse, coeff_mk]
    by_cases ha : a < p
    · by_cases hb : p ∣ b
      · have he' := congrArg (fun k => k % p) he
        dsimp only at he'
        rw [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_zero_of_dvd hb, add_zero,
          Nat.mod_eq_of_lt ha, Nat.add_mod, Nat.mul_mod_left, zero_add,
          Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn] at he'
        exact (hne (Prod.ext he' (by dsimp; omega))).elim
      · simp [hb]
    · simp [ha]
  · exact fun h => (h (Finset.mem_antidiagonal.mpr (Nat.add_comm _ _))).elim

theorem franel_digit_series (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    PowerSeries.mk (franelCoeff (p^2)) =
      digitPrefix p (franelCoeff (p^2)) * digitSparse p (franelCoeff (p^2)) +
      (p : PowerSeries (ZMod (p^2))) * digitPrefix p (logCoeff (p^2)) *
        digitSparse p (fun i => (i : ZMod (p^2)) * franelCoeff (p^2) i) := by
  ext k
  have hn := Nat.mod_lt k (show 0 < p by omega)
  have he : k / p * p + k % p = k := Nat.div_add_mod' k p
  rw [← he, map_add, coeff_mk, mul_assoc, ← map_natCast (PowerSeries.C (R := ZMod (p^2))) p,
    coeff_C_mul, digit_product_coeff _ _ _ hn, digit_product_coeff _ _ _ hn,
    franel_digit _ _ _ hp hn]
  ring

end Q494
