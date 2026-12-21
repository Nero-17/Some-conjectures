import Mathlib

namespace Q494

open PowerSeries

variable {R : Type*} [CommRing R] {t u f : PowerSeries R} {p : ℕ}

theorem cusp_pow_dvd_iff_X (ht : t = X * u) (hu : IsUnit u) :
    t ^ p ∣ f ↔ X ^ p ∣ f := by
  rw [ht, mul_pow]
  constructor
  · exact fun h => dvd_trans (dvd_mul_right _ _) h
  · rintro ⟨g, rfl⟩
    obtain ⟨w, hw⟩ := (show u ^ p ∣ g from (hu.pow p).dvd)
    exact ⟨w, by rw [hw, mul_assoc]⟩

theorem cusp_pow_dvd_iff_coeff (ht : t = X * u) (hu : IsUnit u) :
    t ^ p ∣ f ↔ ∀ n < p, coeff n f = 0 :=
  (cusp_pow_dvd_iff_X ht hu).trans PowerSeries.X_pow_dvd_iff

theorem cusp_trunc_unique (ht : t = X * u) (hu : IsUnit u)
    {P Q : Polynomial R} (hP : P.degree < ↑p) (hQ : Q.degree < ↑p)
    (h : t ^ p ∣ (P : PowerSeries R) - (Q : PowerSeries R)) : P = Q := by
  apply Polynomial.ext
  intro n
  by_cases hn : n < p
  · have e := (cusp_pow_dvd_iff_coeff ht hu).mp h n hn
    rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_coe] at e
    exact sub_eq_zero.mp e
  · have hp : (p : WithBot ℕ) ≤ ↑n := by exact_mod_cast Nat.le_of_not_lt hn
    rw [Polynomial.coeff_eq_zero_of_degree_lt (hP.trans_le hp),
      Polynomial.coeff_eq_zero_of_degree_lt (hQ.trans_le hp)]

end Q494

