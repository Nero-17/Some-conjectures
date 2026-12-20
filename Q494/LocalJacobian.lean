import Q494.PhiLocal
import Q494.T2CurveValue
import Q494.CurveJet
import Q494.ReflectUnits

noncomputable section
namespace Q494.CurveValue
open Q494.PhiEisenstein Q494.Newton
variable {S K : Type*} [CommRing S] [CommRing K] {p : ℕ}

theorem jacDen_map (f : S →+* K) (X Y : S) :
    f (jacDen X Y) = jacDen (f X) (f Y) := by
  simp only [jacDen, phiY, Newton.slope, cubicCoeff, quadraticCoeff, linearCoeff,
    map_pow, map_mul, map_neg, map_add, map_sub, map_ofNat]

theorem jacDen_base : jacDen (36 : K) 36 = 1300561920000000000 := by
  simpa using jacDen_diag (z := (0 : K)) (by ring)

set_option maxHeartbeats 1600000 in
theorem jacDen_deriv (ev : S →+* ZMod (p^2)) (d : S →+ ZMod (p^2))
    (rule : ∀ u v, d (u*v) = d u * ev v + ev u * d v)
    {X Y : S} (hx : ev X = 36) (hy : ev Y = 36) (hdy : d Y = -d X) :
    d (jacDen X Y) = -18063360000000000 * d X := by
  have h2 : d (2 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 2
  have h3 : d (3 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 3
  have h4 : d (4 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 4
  have h12 : d (12 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 12
  have h16 : d (16 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 16
  have h18 : d (18 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 18
  have h48 : d (48 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 48
  have h387 : d (387 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 387
  have h288 : d (288 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 288
  have h864 : d (864 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 864
  have h9568 : d (9568 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 9568
  have h6912 : d (6912 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 6912
  have cube (a : S) : a^3 = a^2 * a := by ring
  simp only [jacDen, phiY, Newton.slope, cubicCoeff, quadraticCoeff, linearCoeff,
    cube, pow_two, rule, map_mul, map_neg, map_sub, map_add, map_ofNat, hx, hy, hdy,
    h2, h3, h4, h12, h16, h18, h48, h387, h288, h864, h9568, h6912]
  ring

theorem jacobian_values (ev : S →+* ZMod (p^2)) (d : S →+ ZMod (p^2))
    (rule : ∀ u v, d (u*v) = d u * ev v + ev u * d v)
    {X Y J C : S} (hx : ev X = 36) (hy : ev Y = 36)
    (hdx : d X = -36) (hdy : d Y = 36)
    (hu : IsUnit (jacDen (36 : ZMod (p^2)) 36)) (hn : IsUnit (9 : ZMod (p^2)))
    (hj : J * jacDen X Y = 9 * jacDen Y X) (hc : d J = 2 * ev J * ev C) :
    ev J = 9 ∧ 2 * ev C = -1 := by
  have ha := congrArg ev hj
  simp only [map_mul, jacDen_map, map_ofNat, hx, hy] at ha
  have hj9 : ev J = 9 := hu.mul_right_cancel ha
  have hb := congrArg d hj
  have h9 : d (9 : S) = 0 := by simpa using CurveJet.deriv_nat ev d rule 9
  rw [rule, rule, jacDen_map, jacDen_map, hx, hy, hj9, h9, map_ofNat,
    jacDen_deriv ev d rule hx hy (by rw [hdx, hdy, neg_neg]),
    jacDen_deriv ev d rule hy hx (by rw [hdx, hdy]), hdx, hdy, jacDen_base] at hb
  have hd : d J = -9 := by
    apply hu.mul_right_cancel
    rw [jacDen_base]
    linear_combination hb
  refine ⟨hj9, hn.mul_left_cancel ?_⟩
  rw [hj9] at hc
  linear_combination hd - hc

theorem jac_units (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    IsUnit (2 : ZMod (p^2)) ∧ IsUnit (9 : ZMod (p^2)) ∧
    IsUnit (phiY (36 : ZMod (p^2)) 36) ∧ IsUnit (jacDen (36 : ZMod (p^2)) 36) := by
  have h := (reflect_units p Fact.out hp).1
  have h2 : IsUnit (2 : ZMod (p^2)) := by simpa using h 2 (by omega) (by decide)
  have h3 : IsUnit (3 : ZMod (p^2)) := by simpa using h 3 (by omega) (by decide)
  have h5 : IsUnit (5 : ZMod (p^2)) := by simpa using h 5 (by omega) (by decide)
  have h7 : IsUnit (7 : ZMod (p^2)) := by simpa using h 7 hp (by decide)
  have h9 : IsUnit (9 : ZMod (p^2)) := by
    rw [show (9 : ZMod (p^2)) = 3^2 by ring]
    exact h3.pow 2
  have hs : IsUnit (phiY (36 : ZMod (p^2)) 36) := by
    rw [show phiY (36 : ZMod (p^2)) 36 = -(2^10 * 9 * 5^4 * 7) by
      unfold phiY Newton.slope cubicCoeff quadraticCoeff linearCoeff
      ring]
    exact ((((h2.pow 10).mul h9).mul (h5.pow 4)).mul h7).neg
  refine ⟨h2, h9, hs, ?_⟩
  unfold jacDen
  rw [show ((36 : ZMod (p^2)) - 16) * (36 + 4) = 2^5 * 5^2 by ring]
  exact ((h2.pow 5).mul (h5.pow 2)).mul (hs.pow 2)

private theorem lift_constants {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    (f : A →+* B) (g : A →+* D) (lift : ∀ a, IsUnit (f a) → IsUnit (g a))
    (hu : IsUnit (2 : B)) (hv : IsUnit (9 : B)) :
    IsUnit (2 : D) ∧ IsUnit (9 : D) := by
  constructor
  · simpa only [map_ofNat] using lift 2 (by simpa only [map_ofNat] using hu)
  · simpa only [map_ofNat] using lift 9 (by simpa only [map_ofNat] using hv)

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3500000
theorem local_jacobian (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (theta : LocalCurve p →+ LocalCurve p)
    (rule : ∀ u v, theta (u*v) = theta u * v + u * theta v)
    (htx : theta (localX p) = -localX p) :
    ∃ J C : LocalCurve p, J * jacDen (localX p) (localY p) =
      9 * jacDen (localY p) (localX p) ∧ theta J = 2 * J * C ∧
      IsUnit (2 * J) ∧ diagonalLocal p J = 9 ∧ 2 * diagonalLocal p C = -1 := by
  obtain ⟨h2, h9, hs, hu⟩ := jac_units p hp
  have hden : IsUnit (jacDen (localX p) (localY p)) := by
    rw [localX, localY, ← jacDen_map]
    apply local_unit_of_diagonal
    rw [jacDen_map, diagonal_X, diagonal_Y]
    exact hu
  have hnum : IsUnit (jacDen (localY p) (localX p)) := by
    rw [localX, localY, ← jacDen_map]
    apply local_unit_of_diagonal
    rw [jacDen_map, diagonal_X, diagonal_Y]
    exact hu
  obtain ⟨htwo, hnine⟩ := lift_constants (diagonal p)
    (algebraMap (Curve p) (LocalCurve p)) (local_unit_of_diagonal p) h2 h9
  obtain ⟨v, hv⟩ := hden.exists_right_inv
  let J := 9 * jacDen (localY p) (localX p) * v
  have hj : J * jacDen (localX p) (localY p) = 9 * jacDen (localY p) (localX p) := by
    unfold J
    rw [mul_assoc, mul_comm v, hv, mul_one]
  have hvu : IsUnit v := IsUnit.of_mul_eq_one (jacDen (localX p) (localY p))
    ((mul_comm _ _).trans hv)
  have hjunit : IsUnit (2 * J) := htwo.mul ((hnine.mul hnum).mul hvu)
  obtain ⟨w, hw⟩ := hjunit.exists_right_inv
  let C := w * theta J
  have hc : theta J = 2 * J * C := by unfold C; rw [← mul_assoc, hw, one_mul]
  let d := (diagonalLocal p).toAddMonoidHom.comp theta
  have hd (u v : LocalCurve p) :
      d (u*v) = d u * diagonalLocal p v + diagonalLocal p u * d v := by
    change diagonalLocal p (theta (u*v)) = diagonalLocal p (theta u) * diagonalLocal p v +
      diagonalLocal p u * diagonalLocal p (theta v)
    rw [rule, map_add, map_mul, map_mul]
  have hdx : d (localX p) = -36 := by
    change diagonalLocal p (theta (localX p)) = -36
    rw [htx, map_neg, diagonalLocal_X]
  have hdy : d (localY p) = 36 := by
    have ht := derivative_phi (diagonalLocal p) d hd (localX p) (localY p)
    rw [local_relation, map_zero, diagonalLocal_X, diagonalLocal_Y, hdx] at ht
    apply hs.mul_left_cancel
    linear_combination -ht
  refine ⟨J, C, hj, hc, hjunit, jacobian_values (diagonalLocal p) d hd
    (diagonalLocal_X p) (diagonalLocal_Y p) hdx hdy hu h9 hj ?_⟩
  change diagonalLocal p (theta J) = _
  rw [hc, map_mul, map_mul, map_ofNat]

end Q494.CurveValue
