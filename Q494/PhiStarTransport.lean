import Q494.PhiStarValue
import Q494.CurveTransport

namespace Q494.PhiEisenstein
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
open Q494.Newton Q494.CurveValue

theorem star_dx (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (theta : LocalCurve p →+ LocalCurve p)
    (rule : ∀ u v, theta (u*v) = theta u * v + u * theta v)
    (htx : theta (localX p) = -localX p) :
    diagonalLocal p (theta (localStar p hp (localX p))) =
      -(p : ZMod (p^2)) * diagonalLocal p (localStar p hp (localX p)) := by
  have hd (n : ℕ) : theta (localX p ^ n) = -(n : LocalCurve p)*localX p ^ n := by
    induction n with
    | zero =>
      have h := rule 1 1
      simp only [one_mul, mul_one] at h
      simp only [pow_zero, Nat.cast_zero, neg_zero, zero_mul]
      linear_combination -h
    | succ n ih =>
      rw [pow_succ (localX p) n, rule, ih, htx, Nat.cast_succ n]
      ring
  rw [localStar_X, hd, map_mul, map_neg, map_natCast]

theorem star_transport_data (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    ∃ Q v : ZMod (p^2),
      diagonalLocal p (localStar p hp (localX p)) = 36 + 36*(p : ZMod (p^2))*Q ∧
      (p : ZMod (p^2)) ∣ diagonalLocal p (localStar p hp (localY p)) - 36 ∧
      phiY (36 + 36*(p : ZMod (p^2))*Q) 36 * v = 1 ∧
      IsUnit (phiY (diagonalLocal p (localStar p hp (localX p)))
        (diagonalLocal p (localStar p hp (localY p)))) ∧
      IsUnit (jacDen (diagonalLocal p (localStar p hp (localX p)))
        (diagonalLocal p (localStar p hp (localY p)))) := by
  obtain ⟨Q, hx⟩ := star_fermat p hp
  have hy := star_y_dvd p hp
  have hq : reduceCoeff p (36 + 36*(p : ZMod (p^2))*Q) = 36 := by
    rw [map_add, map_mul, map_mul, map_natCast, ZMod.natCast_self, mul_zero,
      zero_mul, add_zero, map_ofNat]
  have hxr := (congrArg (reduceCoeff p) hx).trans hq
  have hyr : reduceCoeff p (diagonalLocal p (localStar p hp (localY p))) = 36 := by
    obtain ⟨b, hb⟩ := hy
    have e := congrArg (reduceCoeff p) hb
    rw [map_sub, map_ofNat, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at e
    exact sub_eq_zero.mp e
  obtain ⟨v, hv⟩ := (star_slope_pair p hp _ 36 hq (by rw [map_ofNat])).exists_right_inv
  refine ⟨Q, v, hx, hy, hv, star_slope_pair p hp _ _ hxr hyr, ?_⟩
  have hn (k : ℕ) (hk : 0 < k) (hl : k < p) : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk hl
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using hn 5 (by decide) (by omega)
  unfold jacDen
  refine IsUnit.mul (IsUnit.mul ?_ ?_) ((star_slope_pair p hp _ _ hyr hxr).pow 2)
  · apply slope_unit_lift
    rw [map_sub, hxr, map_ofNat, show (36 : ZMod p)-16 = 2^2*5 by ring]
    exact mul_ne_zero (pow_ne_zero _ h2) h5
  · apply slope_unit_lift
    rw [map_add, hxr, map_ofNat, show (36 : ZMod p)+4 = 2^3*5 by ring]
    exact mul_ne_zero (pow_ne_zero _ h2) h5

end Q494.PhiEisenstein
