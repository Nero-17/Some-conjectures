import Mathlib

namespace Q494

noncomputable def doubleRed (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _

private theorem doubleRed_dvd {p : ℕ} [Fact p.Prime] {x : ZMod (p^2)}
    (h : doubleRed p x = 0) : (p : ZMod (p^2)) ∣ x := by
  have hv : (x.val : ZMod p) = 0 := by
    rw [← map_natCast (doubleRed p), ZMod.natCast_zmod_val, h]
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hv
  refine ⟨(k : ZMod (p^2)), ?_⟩
  rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]

theorem doubleRed_mul {p : ℕ} [Fact p.Prime] {x : ZMod (p^2)}
    (h : doubleRed p x = 0) : (p : ZMod (p^2)) * x = 0 := by
  obtain ⟨k, hk⟩ := doubleRed_dvd h
  rw [hk, ← mul_assoc, ← sq, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem doubleRed_sq {p : ℕ} [Fact p.Prime] {x : ZMod (p^2)}
    (h : doubleRed p x = 0) : x^2 = 0 := by
  obtain ⟨k, hk⟩ := doubleRed_dvd h
  calc
    x^2 = (p : ZMod (p^2)) * x * k := by rw [hk]; ring
    _ = 0 := by rw [doubleRed_mul h, zero_mul]

theorem doubleRed_unit {p : ℕ} [Fact p.Prime] {x : ZMod (p^2)}
    (h : doubleRed p x ≠ 0) : IsUnit x := by
  let y : ZMod (p^2) := (((doubleRed p x)⁻¹).val : ℕ)
  have hy : doubleRed p y = (doubleRed p x)⁻¹ := by
    unfold y
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hz : doubleRed p (1 - x * y) = 0 := by
    rw [map_sub, map_one, map_mul, hy, mul_inv_cancel₀ h, sub_self]
  have hi : x * (y * (2 - x * y)) = 1 := by
    calc
      _ = 1 - (1 - x * y)^2 := by ring
      _ = 1 := by rw [doubleRed_sq hz, sub_zero]
  exact ⟨⟨x, y * (2 - x * y), hi, (mul_comm _ _).trans hi⟩, rfl⟩

end Q494
