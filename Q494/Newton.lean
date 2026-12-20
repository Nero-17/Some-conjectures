import Mathlib

namespace Q494.Newton

variable {R : Type*} [CommRing R]

def phi (X Y : R) : R :=
  X^4 + Y^4 - X^3 * Y^3 + 12 * X^2 * Y^2 * (X + Y)
    + 18 * X * Y * (X^2 + Y^2) - 48 * (X^3 + Y^3)
    + 387 * X^2 * Y^2 + 288 * X * Y * (X + Y)
    + 864 * (X^2 + Y^2) - 9568 * X * Y - 6912 * (X + Y) + 20736

def quartic (a b c d y : R) : R := y^4 + a*y^3 + b*y^2 + c*y + d

def slope (a b c y : R) : R := 4*y^3 + 3*a*y^2 + 2*b*y + c

def cubicCoeff (X : R) := -X^3 + 12*X^2 + 18*X - 48
def quadraticCoeff (X : R) := 12*X^3 + 387*X^2 + 288*X + 864
def linearCoeff (X : R) := 18*X^3 + 288*X^2 - 9568*X - 6912

def phiY (X Y : R) := slope (cubicCoeff X) (quadraticCoeff X) (linearCoeff X) Y

theorem phi_quartic (X Y : R) :
    phi X Y = quartic (cubicCoeff X) (quadraticCoeff X) (linearCoeff X) ((X-12)^4) Y := by
  unfold phi quartic cubicCoeff quadraticCoeff linearCoeff
  ring

theorem quartic_taylor (a b c d y h : R) (hh : h^2 = 0) :
    quartic a b c d (y+h) = quartic a b c d y + slope a b c y * h := by
  unfold quartic slope
  linear_combination (6*y^2 + 4*y*h + h^2 + 3*a*y + a*h + b) * hh

theorem phi_taylor (X Y h : R) (hh : h^2 = 0) :
    phi X (Y+h) = phi X Y + phiY X Y * h := by
  rw [phi_quartic, phi_quartic X Y]
  exact quartic_taylor _ _ _ _ _ _ hh

theorem multiple_sq {p h : R} (hp : p^2 = 0) (hd : p ∣ h) : h^2 = 0 := by
  obtain ⟨z, rfl⟩ := hd
  rw [mul_pow, hp, zero_mul]

theorem lift_iff {p X Y v Z : R} (hp : p^2 = 0) (hv : phiY X Y * v = 1)
    (hz : p ∣ Z - Y) :
    phi X Z = 0 ↔ Z = Y - phi X Y * v := by
  have ht := phi_taylor X Y (Z-Y) (multiple_sq hp hz)
  rw [show Y + (Z-Y) = Z by ring] at ht
  rw [ht]
  constructor
  · intro h
    linear_combination v * h - (Z-Y) * hv
  · intro h
    rw [h]
    linear_combination -phi X Y * hv

theorem newton {p X Y v : R} (hp : p^2 = 0) (hv : phiY X Y * v = 1)
    (hr : p ∣ phi X Y) :
    p ∣ (Y - phi X Y * v) - Y ∧ phi X (Y - phi X Y * v) = 0 := by
  have hd : p ∣ (Y - phi X Y * v) - Y := by
    rw [sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hr v)
  exact ⟨hd, (lift_iff hp hv hd).mpr rfl⟩

theorem map_phi {S : Type*} [CommRing S] (f : R →+* S) (X Y : R) :
    f (phi X Y) = phi (f X) (f Y) := by
  simp only [phi, map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem frobenius_residual (p : ℕ) [Fact p.Prime] {X Y : R} (h : phi X Y = 0) :
    (p : R) ∣ phi (X^p) (Y^p) := by
  let I : Ideal R := Ideal.span {(p : R)}
  let f := Ideal.Quotient.mk I
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change f (phi (X^p) (Y^p)) = 0
  rcases subsingleton_or_nontrivial (R ⧸ I) with hs | hn
  · exact Subsingleton.elim _ _
  have hzero : (p : R ⧸ I) = 0 := by
    rw [← map_natCast f]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
  have hdiv : ringChar (R ⧸ I) ∣ p :=
    (CharP.cast_eq_zero_iff (R ⧸ I) (ringChar (R ⧸ I)) p).mp hzero
  have hchar : ringChar (R ⧸ I) = p := by
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdiv with hone | heq
    · have hbad := (CharP.cast_eq_zero_iff (R ⧸ I) (ringChar (R ⧸ I)) 1).mpr
        (show ringChar (R ⧸ I) ∣ 1 by rw [hone])
      simp at hbad
    · exact heq
  letI : CharP (R ⧸ I) p := hchar ▸ (inferInstance : CharP (R ⧸ I) (ringChar (R ⧸ I)))
  rw [map_phi, map_pow, map_pow]
  change phi (frobenius (R ⧸ I) p (f X)) (frobenius (R ⧸ I) p (f Y)) = 0
  rw [← map_phi, ← map_phi f, h, map_zero, map_zero]

theorem frobenius_lift (p : ℕ) [Fact p.Prime] {X Y v : R}
    (hp : (p : R)^2 = 0) (h : phi X Y = 0) (hv : phiY (X^p) (Y^p) * v = 1) :
    ∃! Z : R, (p : R) ∣ Z - Y^p ∧ phi (X^p) Z = 0 := by
  refine ⟨Y^p - phi (X^p) (Y^p) * v, newton hp hv (frobenius_residual p h), ?_⟩
  intro Z hz
  exact (lift_iff hp hv hz.1).mp hz.2

end Q494.Newton
