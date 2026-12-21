import Q494.DigitWTheta

namespace Q494
open PowerSeries

theorem digit_trace_square (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (W F S : PowerSeries (ZMod (p^2))) (hw : constantCoeff W = 1)
    (hf : constantCoeff F = 1) (hs : constantCoeff S = 1)
    (hsq : S^2 = franelD X) (h : X^p ∣ W^2 * franelD X - F^2) :
    X^p ∣ W*S - F := by
  have hu : IsUnit (W*S + F) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_add, map_mul, hw, hs, hf, one_mul]
    apply doubleRed_unit
    rw [map_add, map_one]
    have hn : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide) hd)
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using hn
  obtain ⟨U, hU⟩ := hu.exists_right_inv
  obtain ⟨T, hT⟩ := h
  refine ⟨T * U, ?_⟩
  rw [← mul_assoc, ← hT, ← hsq, ← mul_pow]
  calc
    _ = (W*S - F) * ((W*S + F) * U) := by rw [hU, mul_one]
    _ = _ := by ring

theorem digit_trace_const {R : Type*} [CommRing R] (F G : PowerSeries R)
    (hf : constantCoeff F = 1) :
    constantCoeff (F^2 + F*digitTheta G - G*digitTheta F) = 1 := by
  simp [digitTheta, hf]

end Q494
