import Q494.T2Transport

namespace Q494

/-- Evaluation and the evaluated derivation may take values in a different
ring from the curve functions.  In particular we differentiate the equality
of functions before identifying the two values of A. -/
theorem weighted_of_curve_transport {S K : Type*} [CommRing S] [CommRing K]
    (ev : S →+* K) (d : S →+ K)
    (leibniz : ∀ u v, d (u * v) = d u * ev v + ev u * d v)
    (P Ax Ay B R Cs : S) (p Q C : K)
    (hp : p ^ 2 = 0) (heP : ev P = p) (hdP : d P = 0)
    (ht : Ay = R * (Ax + P * Cs * B))
    (ha : ev Ay = ev Ax) (hchain : d Ay = -d Ax)
    (hC : 2 * C = -1) (hCs : p * ev Cs = p * C)
    (hdCs : p ∣ d Cs)
    (hR : ev R = 1 - p * Q * C)
    (hdR : d R = ev R * (p * ev Cs - C)) :
    4 * (4 * d Ax + ev Ax) = p * (4 * ev Ax + 4 * d B + ev B) := by
  have hv := congrArg ev ht
  simp only [map_mul, map_add, heP, ha] at hv
  have h2R : 2 * ev R = 2 + p * Q := by
    rw [hR]
    linear_combination -p * Q * hC
  have h2RC : 2 * ev R * (p * ev Cs) = -p := by
    linear_combination p * ev Cs * h2R + 2 * hCs + p * hC + Q * ev Cs * hp
  have hvalue : p * ev B = p * Q * ev Ax := by
    linear_combination 2 * hv + ev Ax * h2R + ev B * h2RC
  have hzero : p * d Cs = 0 := by
    obtain ⟨k, hk⟩ := hdCs
    rw [hk, ← mul_assoc, ← pow_two, hp, zero_mul]
  have hd := congrArg d ht
  simp only [map_add, leibniz, map_mul, heP, hdP, zero_mul, zero_add,
    hzero, hchain, hdR] at hd
  have hlog : 2 * (p * ev Cs - C) = 1 - p := by
    linear_combination 2 * hCs + (p - 1) * hC
  have hderiv : -2 * d Ax =
      (1 - p) * ev Ax + (2 + p * Q) * d Ax - p * d B := by
    linear_combination 2 * hd - 2 * (p * ev Cs - C) * hv +
      ev Ax * hlog + d Ax * h2R + d B * h2RC
  exact diagonal_to_weighted p Q (ev Ax) (d Ax) (ev B) (d B) hp hvalue hderiv

end Q494
