import Q494.CuspTaylor

namespace Q494.CurveValue
open Q494.CuspTaylor Q494.Newton
variable {S K : Type*} [CommRing S] [CommRing K]

private theorem dnat (ev : S →+* K) (d : S →+ K)
    (rule : ∀ u v, d (u*v) = d u * ev v + ev u * d v) (n : ℕ) : d (n : S) = 0 := by
  have h := rule 1 1
  have ho : d 1 = 0 := by simpa using h.symm
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, ho, zero_add]

set_option maxHeartbeats 2000000 in
theorem jacDen_differential (ev : S →+* K) (d : S →+ K)
    (rule : ∀ u v, d (u*v) = d u * ev v + ev u * d v) (X Y : S) :
    d (jacDen X Y) = dDen (ev X) (ev Y) (d X) (d Y) := by
  have h2 : d (2 : S) = 0 := by simpa using dnat ev d rule 2
  have h3 : d (3 : S) = 0 := by simpa using dnat ev d rule 3
  have h4 : d (4 : S) = 0 := by simpa using dnat ev d rule 4
  have h12 : d (12 : S) = 0 := by simpa using dnat ev d rule 12
  have h16 : d (16 : S) = 0 := by simpa using dnat ev d rule 16
  have h18 : d (18 : S) = 0 := by simpa using dnat ev d rule 18
  have h48 : d (48 : S) = 0 := by simpa using dnat ev d rule 48
  have h387 : d (387 : S) = 0 := by simpa using dnat ev d rule 387
  have h288 : d (288 : S) = 0 := by simpa using dnat ev d rule 288
  have h864 : d (864 : S) = 0 := by simpa using dnat ev d rule 864
  have h9568 : d (9568 : S) = 0 := by simpa using dnat ev d rule 9568
  have h6912 : d (6912 : S) = 0 := by simpa using dnat ev d rule 6912
  have cube (a : S) : a^3 = a^2 * a := by ring
  have hs : d (phiY Y X) = dSlope (ev Y) (ev X) (d Y) (d X) := by
    unfold phiY Newton.slope cubicCoeff quadraticCoeff linearCoeff dSlope
    simp only [cube, pow_two, rule, map_mul, map_neg, map_sub, map_add, map_ofNat,
      h2, h3, h4, h12, h16, h18, h48, h387, h288, h864, h9568, h6912, cubicCoeff, quadraticCoeff]
    ring
  have hm : ev (phiY Y X) = phiY (ev Y) (ev X) := by
    simp only [phiY, Newton.slope, cubicCoeff, quadraticCoeff, linearCoeff, map_pow,
      map_mul, map_neg, map_sub, map_add, map_ofNat]
  unfold jacDen dDen
  simp only [pow_two, rule, map_mul, map_sub, map_add, map_ofNat, h4, h16, hm, hs]
  ring

theorem jacobian_cusp_log (ev : S →+* K) (theta : S →+ S)
    (rule : ∀ u v, theta (u*v) = theta u * v + u * theta v)
    {X Y J C : S} {v : K} (hp : phi X Y = 0) (hx : theta X = -X)
    (hj : J * jacDen X Y = 9 * jacDen Y X) (hc : theta J = 2 * J * C)
    (hv : phiY (ev X) (ev Y) * v = 1) :
    2 * ev J * ev C * jacDen (ev X) (ev Y) +
      ev J * dDen (ev X) (ev Y) (-ev X) (ev X * phiY (ev Y) (ev X) * v) =
      9 * dDen (ev Y) (ev X) (ev X * phiY (ev Y) (ev X) * v) (-ev X) := by
  let d := ev.toAddMonoidHom.comp theta
  have hd (a b : S) : d (a*b) = d a * ev b + ev a * d b := by
    change ev (theta (a*b)) = ev (theta a) * ev b + ev a * ev (theta b)
    rw [rule, map_add, map_mul, map_mul]
  have dx : d X = -ev X := by change ev (theta X) = _; rw [hx, map_neg]
  have dy : d Y = ev X * phiY (ev Y) (ev X) * v := by
    have ht := derivative_phi ev d hd X Y
    rw [hp, map_zero, dx] at ht
    linear_combination -v * ht - d Y * hv
  have dj : d J = 2 * ev J * ev C := by
    change ev (theta J) = _
    rw [hc, map_mul, map_mul, map_ofNat]
  have h9 : d (9 : S) = 0 := by simpa using dnat ev d hd 9
  have hm : ev (jacDen X Y) = jacDen (ev X) (ev Y) := by
    simp only [jacDen, phiY, Newton.slope, cubicCoeff, quadraticCoeff, linearCoeff,
      map_pow, map_mul, map_neg, map_add, map_sub, map_ofNat]
  have ht := congrArg d hj
  rw [hd, hd, hm, dj, h9, zero_mul, zero_add, map_ofNat, jacDen_differential ev d hd,
    jacDen_differential ev d hd, dx, dy] at ht
  exact ht

end Q494.CurveValue
