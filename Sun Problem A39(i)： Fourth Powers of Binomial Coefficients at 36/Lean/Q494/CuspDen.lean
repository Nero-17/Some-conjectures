import Q494.DigitSeriesDefs

namespace Q494
open PowerSeries

variable {R : Type*} [CommRing R]

theorem cusp_subst_tail {p : ℕ} (hp : 0 < p) (B F : PowerSeries R)
    (hf : constantCoeff F = 1) :
    X ^ p ∣ subst (X ^ p * B) F - 1 := by
  have hb : HasSubst (X^p * B) := by
    apply HasSubst.of_constantCoeff_zero
    change PowerSeries.constantCoeff (X^p * B) = 0
    rw [map_mul, map_pow, constantCoeff_X, zero_pow hp.ne', zero_mul]
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro k hk
  rw [map_sub, coeff_subst' hb, sub_eq_zero]
  trans ∑ i ∈ ({0} : Finset ℕ), coeff i F * coeff k ((X^p * B)^i)
  · simp only [smul_eq_mul]
    apply finsum_eq_sum_of_support_subset
    intro i hi
    change i ∈ ({0} : Finset ℕ)
    simp only [Finset.mem_singleton]
    by_contra hne
    change coeff i F * coeff k ((X^p * B)^i) ≠ 0 at hi
    apply hi
    have hki := hk.trans_le (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hne))
    rw [mul_pow, ← pow_mul, coeff_X_pow_mul', if_neg (not_le.mpr hki), mul_zero]
  · simp [coeff_zero_eq_constantCoeff_apply, hf]

theorem cusp_denominator {p : ℕ} (hp : 0 < p) (B V F : PowerSeries R)
    (hv : constantCoeff V = 1) (hf : constantCoeff F = 1)
    (hV : V ^ p * B = subst (X ^ p * B) V) :
    ∃ L : PowerSeries R,
      V ^ p * (B * subst (X ^ p * B) F) = 1 + X ^ p * L := by
  obtain ⟨l, hl⟩ := cusp_subst_tail hp B V hv
  obtain ⟨m, hm⟩ := cusp_subst_tail hp B F hf
  refine ⟨l * subst (X ^ p * B) F + m, ?_⟩
  rw [← mul_assoc, hV]
  linear_combination subst (X ^ p * B) F * hl + hm

end Q494


