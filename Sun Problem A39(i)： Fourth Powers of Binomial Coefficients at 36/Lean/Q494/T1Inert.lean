import Mathlib

namespace Q494

section Inert

variable {K : Type*} [Field K] {p : ℕ} [hprime : Fact p.Prime] [hchar : CharP K p]
include hprime hchar

private theorem inert_small_cast (hp : 7 < p) {n : ℕ} (hn : 0 < n) (hle : n ≤ 7) :
    (n : K) ≠ 0 := by
  intro h
  have hd := (CharP.cast_eq_zero_iff K p n).mp h
  have := Nat.le_of_dvd hn hd
  omega

/-- Frobenius exchanges the two factors of 31. -/
theorem inert_norm_factors (hp : 7 < p) {r : K} (hs : r ^ 2 = -30)
    (hf : r ^ p = -r) :
    (1 + r) ≠ 0 ∧ (1 - r) ≠ 0 ∧ (31 : K) ≠ 0 := by
  have htwo : (2 : K) ≠ 0 := by
    simpa using (inert_small_cast (K := K) hp (n := 2) (by decide) (by decide))
  have hF : frobenius K p r = -r := hf
  have ha : 1 + r ≠ 0 := by
    intro h
    have h' := congrArg (frobenius K p) h
    rw [map_add, map_one, hF, map_zero] at h'
    apply htwo
    linear_combination h + h'
  have hb : 1 - r ≠ 0 := by
    intro h
    have h' := congrArg (frobenius K p) h
    rw [map_sub, map_one, hF, map_zero] at h'
    apply htwo
    linear_combination h + h'
  have hn : (31 : K) = (1 + r) * (1 - r) := by linear_combination hs
  exact ⟨ha, hb, by rw [hn]; exact mul_ne_zero ha hb⟩

theorem inert_prefactor (hp : 7 < p) {r : K} (hs : r ^ 2 = -30)
    (hf : r ^ p = -r) :
    (31 : K) ^ (p - 1) / (1 + r) ^ (2 * (p - 1)) = ((1 + r) / (1 - r)) ^ 2 ∧
    ((1 + r) / (1 - r)) ^ 2 ≠ 1 := by
  obtain ⟨ha, hb, hn⟩ := inert_norm_factors hp hs hf
  have hF : frobenius K p r = -r := hf
  have hpow : (1 + r) ^ p = 1 - r := by
    change frobenius K p (1 + r) = _
    rw [map_add, map_one, hF, sub_eq_add_neg]
  have h31 : (31 : K) ^ p = 31 := by
    change frobenius K p (31 : K) = _
    simp only [map_ofNat]
  have he : p - 1 + 1 = p := by omega
  have h31' : (31 : K) ^ (p - 1) = 1 := by
    apply mul_right_cancel₀ hn
    rw [← pow_succ, he, h31, one_mul]
  have hpow' : (1 + r) ^ (p - 1) = (1 - r) / (1 + r) := by
    apply (eq_div_iff ha).mpr
    rw [← pow_succ, he, hpow]
  constructor
  · rw [h31', Nat.mul_comm 2, pow_mul, hpow', one_div, ← inv_pow, inv_div]
  · have h2 : (2 : K) ≠ 0 := by
      simpa using (inert_small_cast (K := K) hp (n := 2) (by decide) (by decide))
    have h3 : (3 : K) ≠ 0 := by
      simpa using (inert_small_cast (K := K) hp (n := 3) (by decide) (by decide))
    have h5 : (5 : K) ≠ 0 := by
      simpa using (inert_small_cast (K := K) hp (n := 5) (by decide) (by decide))
    have hr : r ≠ 0 := by
      intro hz
      apply mul_ne_zero (mul_ne_zero h2 h3) h5
      rw [hz] at hs
      linear_combination hs
    intro h
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hb), one_mul] at h
    apply mul_ne_zero (mul_ne_zero h2 h2) hr
    linear_combination h

/-- Specializing the degree-31 correspondence at its distinguished root. -/
theorem inert_vanish_of_polynomial (hp : 7 < p) {r A A₀ : K} (hs : r ^ 2 = -30)
    (hf : r ^ p = -r) (hA : A₀ = A) (roots : Fin 32 → K) (i : Fin 32)
    (hi : roots i = (31 : K) ^ (p - 1) / (1 + r) ^ (2 * (p - 1)) * A₀)
    (hpoly : (∏ j, (Polynomial.X - Polynomial.C (roots j))) =
      (Polynomial.X - Polynomial.C A) ^ 32) : A = 0 := by
  have h := congrArg (Polynomial.evalRingHom (roots i)) hpoly
  rw [map_prod, map_pow, map_sub] at h
  have hz : (∏ j, (Polynomial.evalRingHom (roots i))
      (Polynomial.X - Polynomial.C (roots j))) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  rw [hz] at h
  have hroot : roots i = A := by
    apply sub_eq_zero.mp
    by_contra hne
    apply pow_ne_zero 32 hne
    simpa using h.symm
  obtain ⟨he, hne⟩ := inert_prefactor hp hs hf
  rw [hi, he, hA] at hroot
  by_contra hnonzero
  apply hne
  apply mul_right_cancel₀ hnonzero
  rw [one_mul]
  exact hroot

end Inert
end Q494
