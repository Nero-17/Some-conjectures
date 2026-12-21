import Q494.Newton
import Q494.DiagonalDerivative

namespace Q494.CurveValue
open Q494.Newton

variable {K : Type*} [CommRing K]

theorem fermat_branch (p : ℕ) (hp : p.Prime) (hlt : 7 < p) :
    (p : K) ∣ (9 : K)^((p-1)/2) - 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    have hc : Nat.Coprime 3 p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
    have hu : IsUnit ((3 : ℕ) : ZMod p) := (ZMod.unitOfCoprime 3 hc).isUnit
    simpa using hu.ne_zero
  have hd : (p : ℤ) ∣ (3 : ℤ)^(p-1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one h3)
  obtain ⟨q, hq⟩ := hd
  have h := congrArg (fun x : ℤ => (x : K)) hq
  dsimp only at h
  push_cast at h
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have he : 2 * ((p-1)/2) = p-1 := by
    obtain ⟨k, hk⟩ := ho
    omega
  refine ⟨(q : K), ?_⟩
  rw [show (9 : K) = 3^2 by norm_num, ← pow_mul, he]
  exact h

/-- The branch at 36. The two displacements have opposite signs. -/
theorem diagonal_lift {p Q Y v : K} (hp : p^2 = 0)
    (hv : phiY (36 + 36*p*Q) 36 * v = 1)
    (hy : p ∣ Y - 36) (he : phi (36 + 36*p*Q) Y = 0) :
    Y = 36 - 36*p*Q := by
  have hx : (36*p*Q)^2 = 0 := by rw [mul_pow, mul_pow, hp]; ring
  have ht : phi (36 + 36*p*Q) (36 - 36*p*Q) = 0 := by
    generalize 36*p*Q = z at hx ⊢
    unfold phi
    linear_combination (1792000 - 2671*z^2 + z^4) * hx
  have hy' : p ∣ (36 - 36*p*Q) - 36 := ⟨-36*Q, by ring⟩
  exact ((lift_iff hp hv hy).mp he).trans ((lift_iff hp hv hy').mp ht).symm

/-- With E = 9^((p-1)/2), clearing the definition of R gives
2 E R = E² + Jstar/J. Fermat's congruence fixes the sign. -/
theorem diagonal_R {p Q C E R J Js : K} (hp : p^2 = 0)
    (hu : IsUnit (2 : K)) (hj : IsUnit J)
    (he : p ∣ E - 1)
    (hdef : 2 * J * E * R = J * E^2 + Js)
    (ht : Js = J - p * Q * (2 * J * C)) :
    R = 1 - p * Q * C := by
  obtain ⟨z, hz⟩ := he
  have heq : E = 1 + p*z := by linear_combination hz
  have huE : IsUnit E := IsUnit.of_mul_eq_one (1 - p*z) (by
    rw [heq]
    linear_combination -z^2 * hp)
  apply ((hu.mul hj).mul huE).mul_left_cancel
  rw [heq] at hdef ⊢
  linear_combination hdef + ht + J * (z^2 + 2*z*Q*C) * hp

/-- Denominator in J after cancelling the two reciprocal-coordinate squares. -/
def jacDen (X Y : K) := (X - 16) * (X + 4) * (phiY Y X)^2

theorem jacDen_diag {z : K} (hz : z^2 = 0) :
    jacDen (36 + z) (36 - z) =
      1300561920000000000 - 18063360000000000 * z := by
  have hs : phiY (36 - z) (36 + z) = -40320000 + 1792000*z := by
    unfold phiY Newton.slope cubicCoeff quadraticCoeff linearCoeff
    linear_combination (158760 - 5342*z - 96*z^2 + 3*z^3) * hz
  unfold jacDen
  rw [hs]
  ring_nf
  rw [show z^4 = 0 by rw [show 4 = 2*2 by decide, pow_mul, hz]; ring,
      show z^3 = 0 by rw [pow_succ, hz, zero_mul], hz]
  ring

theorem jacobian_star {z Js : K} (hz : z^2 = 0)
    (hu : IsUnit (jacDen (36 + z) (36 - z)))
    (he : Js * jacDen (36 + z) (36 - z) = 9 * jacDen (36 - z) (36 + z)) :
    36 * Js = 36 * 9 + 9 * z := by
  have ht := jacDen_diag (z := -z) (by rw [neg_sq, hz])
  rw [← sub_eq_add_neg, sub_neg_eq_add] at ht
  apply hu.mul_right_cancel
  rw [jacDen_diag hz, ht] at he
  rw [jacDen_diag hz]
  linear_combination 36 * he + 162570240000000000 * hz

theorem jacobian_Taylor {p Q C Js : K} (hp : p^2 = 0)
    (h36 : IsUnit (36 : K)) (hC : 2*C = -1)
    (hu : IsUnit (jacDen (36 + 36*p*Q) (36 - 36*p*Q)))
    (he : Js * jacDen (36 + 36*p*Q) (36 - 36*p*Q) =
      9 * jacDen (36 - 36*p*Q) (36 + 36*p*Q)) :
    Js = 9 - p * Q * (2 * 9 * C) := by
  have ht := jacobian_star (z := 36*p*Q) (Js := Js)
    (by rw [mul_pow, mul_pow, hp]; ring) hu he
  apply h36.mul_left_cancel
  linear_combination ht + 324 * p * Q * hC

theorem R_of_lift {p Q C E R Js Y v : K} (hp : p^2 = 0)
    (h2 : IsUnit (2 : K)) (h9 : IsUnit (9 : K)) (h36 : IsUnit (36 : K))
    (hC : 2*C = -1) (he : p ∣ E - 1)
    (hdef : 2 * 9 * E * R = 9 * E^2 + Js)
    (hv : phiY (36 + 36*p*Q) 36 * v = 1)
    (hy : p ∣ Y - 36) (hphi : phi (36 + 36*p*Q) Y = 0)
    (hu : IsUnit (jacDen (36 + 36*p*Q) Y))
    (hj : Js * jacDen (36 + 36*p*Q) Y = 9 * jacDen Y (36 + 36*p*Q)) :
    R = 1 - p * Q * C := by
  rw [diagonal_lift hp hv hy hphi] at hu hj
  exact diagonal_R hp h2 h9 he hdef (jacobian_Taylor hp h36 hC hu hj)

theorem derivative_R {S : Type*} [CommRing S]
    (ev : S →+* K) (d : S →+ K)
    (leibniz : ∀ u v, d (u * v) = d u * ev v + ev u * d v)
    {p C Cs : K} {R J Js : S}
    (hs : R * R * J = Js)
    (hj : d J = 2 * ev J * C)
    (hjs : d Js = p * (2 * ev Js * Cs))
    (hu : IsUnit (2 * ev R * ev J)) :
    d R = ev R * (p * Cs - C) := by
  have hv := congrArg ev hs
  simp only [map_mul] at hv
  have hd := congrArg d hs
  simp only [leibniz, map_mul, hj, hjs] at hd
  apply hu.mul_left_cancel
  linear_combination hd - 2*p*Cs*hv

section Lift
variable {S : Type*} [CommRing S] (ev : S →+* K) (d : S →+ K)
    (leibniz : ∀ u v, d (u * v) = d u * ev v + ev u * d v)

include leibniz in
theorem derivative_phi (X Y : S) :
    d (phi X Y) = phiY (ev Y) (ev X) * d X + phiY (ev X) (ev Y) * d Y := by
  have hc : ∀ n : ℕ, d (n : S) = 0 := by
    have h := leibniz 1 1
    simp only [one_mul, map_one, mul_one] at h
    have ho : d 1 = 0 := by linear_combination -h
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, map_add, ih, ho, zero_add]
  have hn12 : d (12 : S) = 0 := by simpa using hc 12
  have hn18 : d (18 : S) = 0 := by simpa using hc 18
  have hn48 : d (48 : S) = 0 := by simpa using hc 48
  have hn387 : d (387 : S) = 0 := by simpa using hc 387
  have hn288 : d (288 : S) = 0 := by simpa using hc 288
  have hn864 : d (864 : S) = 0 := by simpa using hc 864
  have hn9568 : d (9568 : S) = 0 := by simpa using hc 9568
  have hn6912 : d (6912 : S) = 0 := by simpa using hc 6912
  have hn20736 : d (20736 : S) = 0 := by simpa using hc 20736
  have pow4 (x : S) : x^4 = x^3*x := by ring
  have pow3 (x : S) : x^3 = x^2*x := by ring
  unfold phi phiY Newton.slope cubicCoeff quadraticCoeff linearCoeff
  simp only [pow4, pow3, pow_two, leibniz,
    map_mul, map_add, map_sub, map_ofNat, map_one, hn12, hn18, hn48, hn387, hn288, hn864, hn9568, hn6912, hn20736]
  ring

include leibniz in
theorem derivative_lift {X Y : S} {p : K}
    (hphi : phi X Y = 0) (hx : d X = -p * ev X)
    (hu : IsUnit (phiY (ev X) (ev Y))) :
    p ∣ d Y := by
  have ht := derivative_phi ev d leibniz X Y
  rw [hphi, map_zero, hx] at ht
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  refine ⟨v * phiY (ev Y) (ev X) * ev X, ?_⟩
  linear_combination -v * ht - d Y * hv

/-- Rational functions with invertible denominators, expressed through
the closure rules needed for the two coordinates of the lifted curve. -/
inductive RationalAt (ev : S →+* K) (X Y : S) : S → Prop where
  | x : RationalAt ev X Y X
  | y : RationalAt ev X Y Y
  | one : RationalAt ev X Y 1
  | sub {a b} : RationalAt ev X Y a → RationalAt ev X Y b → RationalAt ev X Y (a-b)
  | mul {a b} : RationalAt ev X Y a → RationalAt ev X Y b → RationalAt ev X Y (a*b)
  | quotient {a b c} : RationalAt ev X Y a → RationalAt ev X Y b →
      IsUnit (ev b) → b*c = a → RationalAt ev X Y c

include leibniz in
theorem derivative_rational {X Y f : S} {p : K}
    (hx : p ∣ d X) (hy : p ∣ d Y) (hf : RationalAt ev X Y f) :
    p ∣ d f := by
  induction hf with
  | x => exact hx
  | y => exact hy
  | one =>
    have h := leibniz 1 1
    simp only [one_mul, map_one, mul_one] at h
    exact ⟨0, by linear_combination -h⟩
  | sub _ _ ha hb => rw [map_sub]; exact dvd_sub ha hb
  | mul _ _ ha hb =>
    rw [leibniz]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
  | @quotient a b c _ _ hu he ha hb =>
    have heq := leibniz b c
    rw [he] at heq
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    refine ⟨v * (i - j * ev c), ?_⟩
    linear_combination -v * heq + v * hi - v * ev c * hj - d c * hv

include leibniz in
theorem derivative_Cstar {X Y Cs : S} {p : K}
    (hphi : phi X Y = 0) (hx : d X = -p * ev X)
    (hu : IsUnit (phiY (ev X) (ev Y))) (hc : RationalAt ev X Y Cs) :
    p ∣ d Cs :=
  derivative_rational ev d leibniz (show p ∣ d X from ⟨-ev X, by rw [hx]; ring⟩)
    (derivative_lift ev d leibniz hphi hx hu) hc

include leibniz in
theorem derivative_star {X Y f : S} {p : K}
    (theta : S →+ K)
    (rule : ∀ u v, theta (u * v) = theta u * ev v + ev u * theta v)
    (hphi : phi X Y = 0) (hx : d X = -p * ev X)
    (htx : theta X = -ev X)
    (hu : IsUnit (phiY (ev X) (ev Y))) (hf : RationalAt ev X Y f) :
    d f = p * theta f := by
  let delta : S →+ K := d - p • theta
  have he (u : S) : delta u = d u - p * theta u := rfl
  have hr (u v : S) : delta (u*v) = delta u * ev v + ev u * delta v := by
    rw [he, he, he, leibniz, rule]
    ring
  have hx0 : delta X = -(0 : K) * ev X := by rw [he, hx, htx]; ring
  have hy := derivative_lift ev delta hr hphi hx0 hu
  have hz := derivative_rational ev delta hr
    (show (0 : K) ∣ delta X by rw [hx0, neg_zero, zero_mul]) hy hf
  rw [zero_dvd_iff, he] at hz
  exact sub_eq_zero.mp hz

end Lift

end Q494.CurveValue

