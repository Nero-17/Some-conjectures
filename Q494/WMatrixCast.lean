import Q494.DoubleCast

namespace Q494
open Polynomial

theorem wm_cancel {p : ℕ} [Fact p.Prime] (m : ℕ) (A : (ZMod (p^2))[X])
    (h : X^m ∣ (p : (ZMod (p^2))[X]) * A) : X^m ∣ A.map (doubleRed p) := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  have hz := Polynomial.X_pow_dvd_iff.mp h i hi
  rw [← map_natCast (C : ZMod (p^2) →+* (ZMod (p^2))[X]), coeff_C_mul] at hz
  rw [coeff_map]
  have hv : ((p * (A.coeff i).val : ℕ) : ZMod (p^2)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hz]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hv
  have hmul : p * p ∣ p * (A.coeff i).val := by
    rw [← sq p]
    exact hd
  have hd' : p ∣ (A.coeff i).val :=
    Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos hmul
  have he := (ZMod.natCast_eq_zero_iff (A.coeff i).val p).mpr hd'
  rw [← map_natCast (doubleRed p), ZMod.natCast_zmod_val] at he
  exact he

theorem wm_cancel_eq {p : ℕ} [Fact p.Prime] (m : ℕ) (A B : (ZMod (p^2))[X])
    (h : X^m ∣ (p : (ZMod (p^2))[X]) * (A-B)) :
    X^m ∣ A.map (doubleRed p) - B.map (doubleRed p) := by
  simpa only [Polynomial.map_sub] using wm_cancel m (A-B) h

end Q494
