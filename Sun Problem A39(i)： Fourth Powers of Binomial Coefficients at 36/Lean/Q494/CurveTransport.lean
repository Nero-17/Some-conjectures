import Q494.T2CurveValue

namespace Q494.CurveValue
open Q494.Newton

variable {S K : Type*} [CommRing S] [CommRing K]

theorem congr_rational (ev evs : S →+* K) {p : K} {X Y f : S}
    (hx : p * evs X = p * ev X) (hy : p * evs Y = p * ev Y)
    (hf : RationalAt ev X Y f) : p * evs f = p * ev f := by
  induction hf with
  | x => exact hx
  | y => exact hy
  | one => rw [map_one, map_one]
  | sub _ _ ha hb =>
    rw [map_sub, map_sub]
    linear_combination ha - hb
  | @mul a b _ _ ha hb =>
    rw [map_mul, map_mul]
    linear_combination evs b * ha + ev a * hb
  | @quotient a b c _ _ hu he ha hb =>
    rw [← he, map_mul, map_mul] at ha
    apply hu.mul_left_cancel
    linear_combination ha - evs c * hb

theorem rational_transfer (ev es : S →+* K) {X Y f : S}
    (hx : (es X - ev X)^2 = 0) (hy : (es Y - ev Y)^2 = 0)
    (hxy : (es X - ev X)*(es Y - ev Y) = 0)
    (hf : RationalAt ev X Y f) : RationalAt es X Y f := by
  have hdiff (a : S) (ha : RationalAt ev X Y a) : (es a - ev a)^2 = 0 := by
    have h1 := congr_rational ev es (p := es X - ev X)
      (by linear_combination hx) (by linear_combination hxy) ha
    have h2 := congr_rational ev es (p := es Y - ev Y)
      (by linear_combination hxy) (by linear_combination hy) ha
    have h3 := congr_rational ev es (p := es a - ev a)
      (by linear_combination h1) (by linear_combination h2) ha
    linear_combination h3
  induction hf with
  | x => exact .x
  | y => exact .y
  | one => exact .one
  | sub _ _ ha hb => exact .sub ha hb
  | mul _ _ ha hb => exact .mul ha hb
  | @quotient a b c _ hb hu he ia ib =>
    apply RationalAt.quotient ia ib _ he
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    apply IsUnit.of_mul_eq_one (v * (2 - es b * v))
    linear_combination -v^2 * hdiff b hb + (1 + ev b*v - 2 * es b*v) * hv

theorem star_rule (ev : S →+* K) (d : S →+ K)
    (leibniz : ∀ u v, d (u*v) = d u * ev v + ev u * d v)
    (star : S →+* S) (theta : S →+ S)
    (rule : ∀ u v, theta (u*v) = theta u * v + u * theta v)
    {p : K} {X Y f : S} (hphi : phi X Y = 0)
    (hx : d (star X) = -p * ev (star X)) (htx : theta X = -X)
    (hu : IsUnit (phiY (ev (star X)) (ev (star Y))))
    (hf : RationalAt (ev.comp star) X Y f) :
    d (star f) = p * ev (star (theta f)) := by
  let es := ev.comp star
  let ds := d.comp star.toAddMonoidHom
  let ts := es.toAddMonoidHom.comp theta
  have hd (u v : S) : ds (u*v) = ds u * es v + es u * ds v := by
    change d (star (u*v)) = d (star u) * ev (star v) + ev (star u) * d (star v)
    rw [map_mul, leibniz]
  have ht (u v : S) : ts (u*v) = ts u * es v + es u * ts v := by
    change es (theta (u*v)) = es (theta u) * es v + es u * es (theta v)
    rw [rule, map_add, map_mul, map_mul]
  have htx' : ts X = -es X := by
    change es (theta X) = -es X
    rw [htx, map_neg]
  exact derivative_star es ds hd ts ht hphi hx htx' hu hf

theorem square_from_definition {P E J Js R : S}
    (hp : P^2 = 0) (hu : IsUnit (2*J*E))
    (hd : 2 * J * E * R = J * E^2 + Js) (he : P ∣ Js - J * E^2) :
    R * R * J = Js := by
  have hz := multiple_sq hp he
  apply (hu.pow 2).mul_left_cancel
  linear_combination J * (2 * J * E * R + (J * E^2 + Js)) * hd + J * hz

theorem weighted_of_star_transport
    (ev : S →+* K) (d : S →+ K)
    (leibniz : ∀ u v, d (u*v) = d u * ev v + ev u * d v)
    (star : S →+* S) (theta : S →+ S)
    (rule : ∀ u v, theta (u*v) = theta u * v + u * theta v)
    (hd : ∀ f, d f = ev (theta f))
    (P X Y J C E R Ax Ay B : S) (p Q v : K)
    (hP : P^2 = 0) (heP : ev P = p) (hdP : d P = 0)
    (h2 : IsUnit (2 : K)) (h9 : IsUnit (9 : K)) (h36 : IsUnit (36 : K))
    (hphi : phi X Y = 0) (hx : ev X = 36) (hy : ev Y = 36)
    (hxs : ev (star X) = 36 + 36*p*Q) (hys : p ∣ ev (star Y) - 36)
    (hv : phiY (36 + 36*p*Q) 36 * v = 1)
    (hu : IsUnit (phiY (ev (star X)) (ev (star Y))))
    (htx : theta X = -X) (hdx : d (star X) = -p * ev (star X))
    (hj : J * jacDen X Y = 9 * jacDen Y X)
    (hden : IsUnit (jacDen (ev (star X)) (ev (star Y))))
    (hj9 : ev J = 9) (hc : 2 * ev C = -1) (hlog : theta J = 2 * J * C)
    (hc0 : RationalAt ev X Y C) (hj0 : RationalAt ev X Y J)
    (he : p ∣ ev E - 1) (hroot : 2*J*E*R = J*E^2 + star J)
    (hunit : IsUnit (2*J*E)) (hres : P ∣ star J - J * E^2)
    (ht : Ay = R * (Ax + P * star C * B))
    (ha : ev Ay = ev Ax) (hchain : d Ay = -d Ax) :
    4 * (4 * d Ax + ev Ax) = p * (4 * ev Ax + 4 * d B + ev B) := by
  have hp : p^2 = 0 := by rw [← heP, ← map_pow, hP, map_zero]
  have hx' : p * (ev.comp star) X = p * ev X := by
    rw [RingHom.comp_apply, hxs, hx]
    linear_combination 36 * Q * hp
  have hy' : p * (ev.comp star) Y = p * ev Y := by
    obtain ⟨k, hk⟩ := hys
    rw [RingHom.comp_apply, hy]
    linear_combination p * hk + k * hp
  have hCs := congr_rational ev (ev.comp star) hx' hy' hc0
  have hdx' : p ∣ (ev.comp star) X - ev X := by
    rw [RingHom.comp_apply, hxs, hx]
    exact ⟨36*Q, by ring⟩
  have hdy' : p ∣ (ev.comp star) Y - ev Y := by
    rw [RingHom.comp_apply, hy]
    exact hys
  have hxy : ((ev.comp star) X - ev X) * ((ev.comp star) Y - ev Y) = 0 := by
    obtain ⟨i, hi⟩ := hdx'
    obtain ⟨j, hj'⟩ := hdy'
    rw [hi, hj']
    linear_combination i*j*hp
  have hcs := rational_transfer ev (ev.comp star)
    (multiple_sq hp hdx') (multiple_sq hp hdy') hxy hc0
  have hjs := rational_transfer ev (ev.comp star)
    (multiple_sq hp hdx') (multiple_sq hp hdy') hxy hj0
  have hdCs := star_rule ev d leibniz star theta rule hphi hdx htx hu hcs
  have hdJs := star_rule ev d leibniz star theta rule hphi hdx htx hu hjs
  simp only [hlog, map_mul, map_ofNat] at hdJs
  have hdJ : d J = 2 * ev J * ev C := by rw [hd, hlog, map_mul, map_mul, map_ofNat]
  have hphi' := congrArg (ev.comp star) hphi
  rw [map_phi, RingHom.comp_apply, RingHom.comp_apply, hxs, map_zero] at hphi'
  have hroot' := congrArg ev hroot
  simp only [map_mul, map_add, map_pow, map_ofNat, hj9] at hroot'
  have hj' := congrArg (ev.comp star) hj
  have hmap (f : S →+* K) (a b : S) :
      f (jacDen a b) = jacDen (f a) (f b) := by
    simp only [jacDen, phiY, Newton.slope, cubicCoeff, quadraticCoeff, linearCoeff,
      map_pow, map_mul, map_neg, map_add, map_sub, map_ofNat]
  rw [map_mul, map_mul, hmap, hmap, map_ofNat] at hj'
  simp only [RingHom.comp_apply, hxs] at hj'
  rw [hxs] at hden
  have hR := R_of_lift hp h2 h9 h36 hc he hroot' hv hys hphi' hden hj'
  have hur : IsUnit (ev R) := IsUnit.of_mul_eq_one (1 + p*Q*ev C) (by
    rw [hR]
    linear_combination -(Q*ev C)^2 * hp)
  have huj : IsUnit (ev J) := by rw [hj9]; exact h9
  have hdR := derivative_R ev d leibniz (square_from_definition hP hunit hroot hres)
    hdJ hdJs ((h2.mul hur).mul huj)
  exact weighted_of_curve_transport ev d leibniz P Ax Ay B R (star C) p Q (ev C)
    hp heP hdP ht ha hchain hc hCs ⟨_, hdCs⟩ hR hdR

end Q494.CurveValue
