import Q494.EtaRatio
import Q494.CuspPair

namespace Q494
open Eta

variable {S : Type*} [CommRing S]

theorem cusp_star_mod (p : ℕ) {J Js Fx Fy FT FT3 Z Cs : S}
    (hu : IsUnit Fy) (h : Fx ^ 2 = J * Fy ^ 2)
    (hs : FT ^ 2 = Js * (1 + 2 * (p : S) * Z * Cs) * FT3 ^ 2)
    (hx : (p : S) ∣ FT - Fx ^ p) (hy : (p : S) ∣ FT3 - Fy ^ p) :
    (p : S) ∣ Js - J ^ p := by
  let I : Ideal S := Ideal.span {(p : S)}
  let f := Ideal.Quotient.mk I
  have he (a b : S) (hd : (p : S) ∣ a - b) : f a = f b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  have hz : f (p : S) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hh := congrArg f hs
  rw [map_pow, map_mul, map_mul, map_add, map_one, map_mul, map_mul, map_mul, hz,
    mul_zero, zero_mul, zero_mul, add_zero, mul_one, map_pow, he _ _ hx, he _ _ hy] at hh
  have ht : (Fx ^ p) ^ 2 = J ^ p * (Fy ^ p) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm p 2, pow_mul, h, mul_pow, ← pow_mul, Nat.mul_comm 2 p, pow_mul]
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change f (Js - J ^ p) = 0
  rw [map_sub, sub_eq_zero]
  apply (((hu.pow p).map f).pow 2).mul_right_cancel
  rw [← hh, ← map_pow, ht, map_mul, map_pow f (Fy ^ p)]

theorem cusp_corrected_inputs (p : ℕ) (ho : Odd p) {J Js invJp half : S}
    (hp : (p : S)^2 = 0) (hv : J^p * invJp = 1) (hh : 2 * half = 1)
    (hd : (p : S) ∣ Js - J ^ p) :
    correctedRatio p J Js invJp half ^ 2 * J = Js ∧
    (p : S) ∣ correctedRatio p J Js invJp half - J ^ ((p-1)/2) := by
  refine ⟨correctedRatio_square p ho hp hv hh hd, ?_⟩
  unfold correctedRatio
  rw [mul_add, mul_one, add_sub_cancel_left, show Js * invJp - 1 =
    (Js - J^p) * invJp by rw [sub_mul, hv]]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _

end Q494

