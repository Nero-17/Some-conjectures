import Q494.PhiLocal

namespace Q494.PhiEisenstein

private theorem unit_of_square_zero_difference {R : Type*} [CommRing R]
    {u b : R} (hu : IsUnit u) (h : (b-u)^2 = 0) : IsUnit b := by
  have e : b * (2*u-b) = u^2 := by linear_combination -h
  have hm : IsUnit (b * (2*u-b)) := e.symm ▸ hu.pow 2
  obtain ⟨v,hv⟩ := hm.exists_right_inv
  exact IsUnit.of_mul_eq_one ((2*u-b)*v) (by rwa [← mul_assoc])

theorem star_map_unit {S : Type*} [CommRing S] (p : ℕ) (hp : (p : S)^2 = 0)
    {a : S} (ha : IsUnit a) (b : S)
    (hb : (p : S) ∣ b - a^p) :
    IsUnit b := by
  apply unit_of_square_zero_difference (ha.pow p)
  obtain ⟨c, hc⟩ := hb
  rw [hc, mul_pow, hp, zero_mul]

end Q494.PhiEisenstein
