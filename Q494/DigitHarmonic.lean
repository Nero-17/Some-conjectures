import Q494.T2Transport

namespace Q494
open Finset

private theorem harmonic_pair {R : Type*} [CommRing R] (a b x y t : R)
    (ha : a*x = 1) (hb : b*y = 1) (hs : a+b = t) (ht : t^2 = 0) :
    t*x + t*y = 0 := by
  linear_combination -t*y*ha - t*x*hb + t*x*y*hs + x*y*ht

theorem digit_harmonic (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (p : ZMod (p^2)) * harmonicCoeff (p^2) (p-1) = 0 := by
  have hu (i : ℕ) (hi : i < p) (hpos : 0 < i) : IsUnit (i : ZMod (p^2)) := by
    have h : i.Coprime p :=
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hpos hi)).symm
    exact (ZMod.unitOfCoprime i (h.pow_right 2)).isUnit
  have htwo : IsUnit (2 : ZMod (p^2)) := by simpa using hu 2 hp (by decide)
  suffices h : 2 * ((p : ZMod (p^2)) * harmonicCoeff (p^2) (p-1)) = 0 by
    have hi := ZMod.mul_inv_of_unit _ htwo
    linear_combination (2 : ZMod (p^2))⁻¹ * h -
      ((p : ZMod (p^2)) * harmonicCoeff (p^2) (p-1)) * hi
  rw [two_mul, harmonicCoeff, mul_sum]
  let f (j : ℕ) := (p : ZMod (p^2)) * ((j+1 : ℕ) : ZMod (p^2))⁻¹
  calc
    _ = ∑ j ∈ range (p-1), (f j + f (p-1-1-j)) := by
      rw [sum_add_distrib, sum_range_reflect]
    _ = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' := mem_range.mp hj
      exact harmonic_pair _ _ _ _ _
        (ZMod.mul_inv_of_unit _ (hu (j+1) (by omega) (by omega)))
        (ZMod.mul_inv_of_unit _ (hu (p-1-1-j+1) (by omega) (by omega)))
        (by rw [← Nat.cast_add, show j+1+(p-1-1-j+1) = p by omega])
        (by rw [← Nat.cast_pow, ZMod.natCast_self])

end Q494

