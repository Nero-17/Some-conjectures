import Mathlib

namespace Q494.Eta

/-- Homogeneous coordinates, allowing infinity. -/
def cuspEquivalent (p q x y : ℤ) : Prop :=
  ∃ a b c d : ℤ, a*d - b*c = 1 ∧ 10 ∣ c ∧ a*p+b*q = x ∧ c*p+d*q = y

theorem cuspRepresentatives :
    cuspEquivalent 1 0 1 10 ∧ cuspEquivalent 0 1 1 1 ∧
    cuspEquivalent 1 2 1 2 ∧ cuspEquivalent 1 5 1 5 := by
  exact ⟨⟨1,0,10,1, by decide⟩, ⟨1,1,0,1, by decide⟩,
    ⟨1,0,0,1, by decide⟩, ⟨1,0,0,1, by decide⟩⟩

/-- For a reduced fraction with denominator dividing 10 its denominator
is recovered from the gcd after a Gamma_0(10) transformation. -/
theorem denominator_preserved {p q x y : ℤ} (he : cuspEquivalent p q x y) :
    ∀ k : ℤ, k ∣ 10 → (k ∣ q ↔ k ∣ y) := by
  obtain ⟨a,b,c,d,det,hc,rfl,rfl⟩ := he
  intro k hk
  have hkc := dvd_trans hk hc
  constructor
  · intro hq
    exact dvd_add (dvd_mul_of_dvd_left hkc _) (dvd_mul_of_dvd_right hq _)
  · intro hy
    have e : q = a*(c*p+d*q)-c*(a*p+b*q) := by
      linear_combination -q * det
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hy a) (dvd_mul_of_dvd_left hkc (a*p+b*q))

end Q494.Eta
