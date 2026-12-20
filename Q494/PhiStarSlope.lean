import Q494.PhiLocal

namespace Q494.PhiEisenstein

private theorem slope_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x y : R) :
    f (Newton.phiY x y) = Newton.phiY (f x) (f y) := by
  simp [Newton.phiY, Newton.slope, Newton.cubicCoeff, Newton.quadraticCoeff,
    Newton.linearCoeff, map_ofNat]

theorem slope_unit_lift (p : ℕ) [Fact p.Prime] (a : ZMod (p^2))
    (h : reduceCoeff p a ≠ 0) : IsUnit a := by
  rw [← ZMod.natCast_zmod_val a] at h ⊢
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at h
  exact (ZMod.isUnit_iff_coprime _ _).mpr
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h).symm.pow_right 2)

theorem star_slope_pair (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (x y : ZMod (p^2)) (hx : reduceCoeff p x = 36) (hy : reduceCoeff p y = 36) :
    IsUnit (Newton.phiY x y) := by
  apply slope_unit_lift p
  rw [slope_map, hx, hy]
  have hn (k : ℕ) (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk hkp
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using hn 3 (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using hn 5 (by decide) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by simpa using hn 7 (by decide) hp
  rw [show Newton.phiY (36 : ZMod p) 36 = -(2^10*3^2*5^4*7) by
    unfold Newton.phiY Newton.slope Newton.cubicCoeff Newton.quadraticCoeff Newton.linearCoeff
    ring]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ h2) (pow_ne_zero _ h3)) (pow_ne_zero _ h5)) h7)

theorem star_slope_unit (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    IsUnit (Newton.phiY (localX p ^ p) (localY p ^ p)) := by
  rw [localX, localY, ← map_pow, ← map_pow, ← slope_map]
  apply local_unit_of_diagonal p
  rw [slope_map, map_pow, map_pow, diagonal_X, diagonal_Y]
  have hf : reduceCoeff p ((36 : ZMod (p^2))^p) = 36 := by
    rw [map_pow, map_ofNat]
    simpa only [ZMod.card] using (FiniteField.pow_card (36 : ZMod p))
  exact star_slope_pair p hp _ _ hf hf

end Q494.PhiEisenstein
