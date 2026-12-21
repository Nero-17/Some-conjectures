import Q494.DoubleCast

namespace Q494

theorem double_scalar {p : ℕ} [Fact p.Prime] (hp : 7 < p)
    (A dA ddA D dD T : ZMod (p^2))
    (hA : doubleRed p A = 0) (hD : doubleRed p D ≠ 0)
    (hE : 2*D*A*ddA - D*dA^2 + dD*A*dA - 4*T*A^2 = 0)
    (ordinary : doubleRed p dA = 0 → doubleRed p ddA ≠ 0) :
    A = 0 ∧ doubleRed p dA = 0 ∧ doubleRed p ddA ≠ 0 := by
  have hd : doubleRed p dA = 0 := by
    have e := congrArg (doubleRed p) hE
    simp only [map_sub, map_add, map_mul, map_pow, map_zero, hA,
      zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero,
      zero_sub, neg_eq_zero] at e
    exact pow_eq_zero ((mul_eq_zero.mp e).resolve_left hD)
  have hdd := ordinary hd
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have bad := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using h)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)) bad
  refine ⟨?_, hd, hdd⟩
  have unit : IsUnit (2*D*ddA + dD*dA) := by
    apply doubleRed_unit
    simp only [map_add, map_mul, map_ofNat, hd, mul_zero, add_zero]
    exact mul_ne_zero (mul_ne_zero two hD) hdd
  rw [doubleRed_sq hd, doubleRed_sq hA, mul_zero, mul_zero, sub_zero, sub_zero] at hE
  apply unit.mul_right_cancel
  simp only [zero_mul, mul_zero]
  linear_combination hE

end Q494
