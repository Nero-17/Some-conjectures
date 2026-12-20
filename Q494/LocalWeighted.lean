import Q494.LocalJacobian
import Q494.PhiStarTransport
import Q494.PhiLocalRational

noncomputable section
namespace Q494.CurveValue
open Q494.PhiEisenstein Q494.CurveJet
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3500000

theorem local_root_residue (p : ℕ) [Fact p.Prime] (hp : 7 < p) (J : LocalCurve p) :
    (p : LocalCurve p) ∣ localStar p hp J - J * (J^((p-1)/2))^2 := by
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : (p-1)/2 * 2 + 1 = p := by obtain ⟨k, hk⟩ := ho; omega
  have hpow : J * (J^((p-1)/2))^2 = J^p := by
    rw [← pow_mul, ← pow_succ', he]
  rw [hpow]
  exact localStar_mod p hp J

theorem local_inverse_jet {p : ℕ} [Fact p.Prime] (hp : 7 < p)
    (d : LocalCurve p →+ ZMod (p^2))
    (rule : ∀ a b, d (a*b) = d a * diagonalLocal p b + diagonalLocal p a * d b)
    (x X : LocalCurve p) (s : ZMod (p^2))
    (hx : x * X = 1) (he : diagonalLocal p X = 36) (hd : d X = -s*36) :
    diagonalLocal p x = 36⁻¹ ∧ d x = s * diagonalLocal p x := by
  have h36 := (reflect_units p Fact.out hp).2.1
  have hu : IsUnit (36 : ZMod (p^2)) := IsUnit.of_mul_eq_one _ h36
  have ht := congrArg (diagonalLocal p) hx
  rw [map_mul, he, map_one] at ht
  have hz := congrArg d hx
  rw [rule, he, hd, deriv_one (diagonalLocal p) d rule] at hz
  constructor
  · apply hu.mul_right_cancel
    rw [ht, mul_comm, h36]
  · apply hu.mul_right_cancel
    linear_combination hz

set_option maxHeartbeats 2200000 in
theorem local_weighted (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (ι : ZMod (p^2) →+* LocalCurve p) (x y J C R : LocalCurve p)
    (hx : x * localX p = 1) (hy : y * localY p = 1)
    (theta : LocalCurve p →+ LocalCurve p)
    (rule : ∀ u v, theta (u*v) = theta u * v + u * theta v)
    (htx : theta (localX p) = -localX p)
    (hj : J * jacDen (localX p) (localY p) = 9 * jacDen (localY p) (localX p))
    (hlog : theta J = 2 * J * C)
    (hroot : 2*J*J^((p-1)/2)*R = J*(J^((p-1)/2))^2 + localStar p hp J)
    (ht : trunc ι franelCoeff y =
      R * (trunc ι franelCoeff x + (p : LocalCurve p) * localStar p hp C * trunc ι logCoeff x)) :
    WeightedJet p := by
  obtain ⟨h2, h9, hs, hu⟩ := jac_units p hp
  have h36 : IsUnit (36 : ZMod (p^2)) :=
    IsUnit.of_mul_eq_one _ (reflect_units p Fact.out hp).2.1
  obtain ⟨J', C', hj', hc', hjunit, hj9, hc⟩ := local_jacobian p hp theta rule htx
  have hden : IsUnit (jacDen (localX p) (localY p)) := by
    rw [localX, localY, ← jacDen_map]
    apply local_unit_of_diagonal
    rw [jacDen_map, diagonal_X, diagonal_Y]
    exact hu
  have heq : J' = J := hden.mul_right_cancel (hj'.trans hj.symm)
  subst J'
  have heqC : C' = C := hjunit.mul_left_cancel (hc'.symm.trans hlog)
  subst C'
  have hj1 : IsUnit J := by
    obtain ⟨w, hw⟩ := hjunit.exists_right_inv
    exact IsUnit.of_mul_eq_one (2*w) (by linear_combination hw)
  have he : (p : ZMod (p^2)) ∣ diagonalLocal p (J^((p-1)/2)) - 1 := by
    rw [map_pow, hj9]
    exact fermat_branch p Fact.out hp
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
    have hph := derivative_phi (diagonalLocal p) d hd (localX p) (localY p)
    rw [local_relation, map_zero, diagonalLocal_X, diagonalLocal_Y, hdx] at hph
    apply hs.mul_left_cancel
    linear_combination -hph
  obtain ⟨ex, dx⟩ := local_inverse_jet hp d hd x (localX p) 1 hx (diagonalLocal_X p)
    (by rw [hdx]; ring)
  obtain ⟨ey, dy⟩ := local_inverse_jet hp d hd y (localY p) (-1) hy (diagonalLocal_Y p)
    (by rw [hdy]; ring)
  have da := deriv_trunc ι (diagonalLocal p) d hd x ex 1 dx franelCoeff
  have db := deriv_trunc ι (diagonalLocal p) d hd x ex 1 dx logCoeff
  have day := deriv_trunc ι (diagonalLocal p) d hd y ey (-1) dy franelCoeff
  obtain ⟨Q, v, hxs, hys, hv, hsu, hsd⟩ := star_transport_data p hp
  have hw := weighted_of_star_transport (diagonalLocal p) d hd (localStar p hp) theta
    rule (fun _ => rfl) (p : LocalCurve p) (localX p) (localY p) J C (J^((p-1)/2)) R
    (trunc ι franelCoeff x) (trunc ι franelCoeff y) (trunc ι logCoeff x)
    (p : ZMod (p^2)) Q v (local_p_sq p) (map_natCast _ p)
    (deriv_nat (diagonalLocal p) d hd p) h2 h9 h36 (local_relation p)
    (diagonalLocal_X p) (diagonalLocal_Y p) hxs hys hv hsu htx (star_dx p hp theta rule htx)
    hj hsd hj9 hc hlog (local_rational p C) (local_rational p J) he hroot
    (hjunit.mul (hj1.pow _)) (local_root_residue p hp J) ht
    (by rw [eval_trunc ι (diagonalLocal p) y ey, eval_trunc ι (diagonalLocal p) x ex])
    (by rw [da, day, neg_one_mul, one_mul])
  simpa only [WeightedJet, da, db, one_mul, eval_trunc ι (diagonalLocal p) x ex] using hw

theorem local_JCR (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (theta : LocalCurve p →+ LocalCurve p)
    (rule : ∀ u v, theta (u*v) = theta u * v + u * theta v)
    (htx : theta (localX p) = -localX p) :
    ∃ J C R : LocalCurve p,
      J * jacDen (localX p) (localY p) = 9 * jacDen (localY p) (localX p) ∧
      theta J = 2 * J * C ∧ IsUnit (2*J) ∧
      2*J*J^((p-1)/2)*R = J*(J^((p-1)/2))^2 + localStar p hp J ∧
      R*R*J = localStar p hp J ∧ (p : LocalCurve p) ∣ R - J^((p-1)/2) := by
  obtain ⟨J, C, hj, hc, hu, _, _⟩ := local_jacobian p hp theta rule htx
  have hj1 : IsUnit J := by
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    exact IsUnit.of_mul_eq_one (2*w) (by linear_combination hw)
  let E := J^((p-1)/2)
  have hunit : IsUnit (2*J*E) := hu.mul (hj1.pow _)
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  let R := v * (J*E^2 + localStar p hp J)
  have hr : 2*J*E*R = J*E^2 + localStar p hp J := by
    unfold R
    rw [← mul_assoc, hv, one_mul]
  have hres : (p : LocalCurve p) ∣ localStar p hp J - J*E^2 := local_root_residue p hp J
  refine ⟨J, C, R, hj, hc, hu, hr, square_from_definition (local_p_sq p) hunit hr hres, ?_⟩
  obtain ⟨k, hk⟩ := hres
  change (p : LocalCurve p) ∣ R - E
  refine ⟨v*k, ?_⟩
  apply hunit.mul_left_cancel
  linear_combination hr + hk - (p : LocalCurve p)*k*hv

end Q494.CurveValue
