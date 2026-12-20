import Q494.DigitSeriesDefs

namespace Q494
open PowerSeries Finset
variable {R : Type*} [CommRing R]

private theorem digit_subst_finite (p : ℕ) (hp : 0 < p) (f : ℕ → R)
    (B : PowerSeries R) (n k : ℕ) (hk : k ≤ n) :
    coeff k (subst (X^p * B) (PowerSeries.mk f)) =
      coeff k (∑ i ∈ range (n+1), C (f i) * (X^p * B)^i) := by
  have hb : HasSubst (X^p * B) := by
    apply HasSubst.of_constantCoeff_zero
    change PowerSeries.constantCoeff (X^p * B) = 0
    rw [map_mul, map_pow, constantCoeff_X, zero_pow hp.ne', zero_mul]
  rw [coeff_subst' hb, map_sum]
  simp only [coeff_mk, smul_eq_mul, coeff_C_mul]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  change i ∈ range (n+1)
  by_contra h
  have hki : k < p*i := lt_of_lt_of_le
    (by simp only [mem_range] at h; omega : k < i) (Nat.le_mul_of_pos_left i hp)
  change f i * coeff k ((X^p * B)^i) ≠ 0 at hi
  rw [mul_pow, ← pow_mul, coeff_X_pow_mul', if_neg (not_le.mpr hki), mul_zero] at hi
  exact hi rfl

private theorem digit_sparse_finite (p : ℕ) (hp : 0 < p) (f : ℕ → R)
    (n k : ℕ) (hk : k ≤ n) :
    coeff k (digitSparse p f) =
      coeff k (∑ i ∈ range (n+1), C (f i) * ((X : PowerSeries R)^p)^i) := by
  simp only [digitSparse, coeff_mk, map_sum, coeff_C_mul, ← pow_mul]
  by_cases hd : p ∣ k
  · obtain ⟨j, rfl⟩ := hd
    rw [if_pos (dvd_mul_right p j), Nat.mul_div_cancel_left j hp, sum_eq_single j]
    · simp [coeff_X_pow]
    · intro i _ hij
      have hne : p*i ≠ p*j := fun h => hij (Nat.eq_of_mul_eq_mul_left hp h)
      simp [coeff_X_pow, hne, Ne.symm hne]
    · intro h
      exact (h (mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left j hp).trans hk)))).elim
  · rw [if_neg hd]
    symm
    refine sum_eq_zero fun i _ => ?_
    have hne : k ≠ p*i := fun h => hd ⟨i,h⟩
    simp [coeff_X_pow, hne, Ne.symm hne]

private theorem digit_taylor_pow (a : PowerSeries R) (ha : a^2 = 0) (i : ℕ) :
    (1+a)^i = 1 + (i : PowerSeries R)*a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (i : PowerSeries R) * ha

theorem digit_series_taylor (p : ℕ) (hp : 0 < p) (f : ℕ → R) (c Z : PowerSeries R)
    (hc : c^2=0) :
    subst ((X : PowerSeries R)^p * (1+c*Z)) (PowerSeries.mk f) =
      digitSparse p f + c * Z * digitSparse p (fun i => (i : R)*f i) := by
  have hz : (c*Z)^2 = 0 := by rw [mul_pow, hc, zero_mul]
  ext n
  rw [digit_subst_finite p hp f _ n n le_rfl, map_add,
    digit_sparse_finite p hp f n n le_rfl]
  have ht : coeff n (c * Z * digitSparse p (fun i => (i : R)*f i)) =
      coeff n (c * Z * (∑ i ∈ range (n+1), C ((i : R)*f i) * ((X : PowerSeries R)^p)^i)) := by
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun ij hij => ?_
    have he := mem_antidiagonal.mp hij
    rw [digit_sparse_finite p hp (fun i => (i : R)*f i) n ij.2 (by omega)]
  rw [ht, ← map_add, mul_sum, ← sum_add_distrib]
  apply congrArg (coeff n)
  refine sum_congr rfl fun i hi => ?_
  rw [mul_pow, digit_taylor_pow _ hz, map_mul, map_natCast]
  ring

end Q494

