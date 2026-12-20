import Q494.T1InertDifference

namespace Q494.Modular
open Polynomial

variable {D : Type*} [CommRing D]

theorem inert_scaled_top {ι : Type*} (d : D) (r : ι → D)
    (s : Finset ι) (j : ℕ) (hj : s.card ≤ j) :
    (∏ i ∈ s, (C d * X - C (r i))).coeff j =
      if s.card = j then d^s.card else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j <;> simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hj ⊢
    cases j with
    | zero => omega
    | succ k =>
      rw [Finset.prod_insert hi, sub_mul, mul_assoc, coeff_sub,
        coeff_C_mul, coeff_C_mul, coeff_X_mul, ih k (by omega), ih (k+1) (by omega),
        if_neg (by omega : s.card ≠ k+1), mul_zero, sub_zero]
      by_cases h : s.card = k
      · simp [h,pow_succ']
      · simp [h]

theorem inertDifference_tail (d : D) (r : Option (ZMod 31) → D) (A : D)
    (j : ℕ) (hj : 32 ≤ j) : (inertDifference d r A).coeff j = 0 := by
  have hc : (Finset.univ : Finset (Option (ZMod 31))).card = 32 := by
    simp [Fintype.card_option,ZMod.card]
  have he : C (d^32) * (X - C A)^32 =
      ∏ _i : Option (ZMod 31), (C d * X - C (d*A)) := by
    rw [Finset.prod_const, hc, map_mul, ← mul_sub, mul_pow, map_pow]
  have h : (Finset.univ : Finset (Option (ZMod 31))).card ≤ j := by rw [hc]; exact hj
  unfold inertDifference
  rw [he, coeff_sub, inert_scaled_top d r _ j h,
    inert_scaled_top d (fun _ : Option (ZMod 31) => d*A) _ j h, sub_self]

theorem inertDifference_of_coefficients (d : D) (r : Option (ZMod 31) → D)
    (A T : D) (c : ℂ →+* D) (a : ℕ → ℕ → ℂ) (n : ℕ → ℕ)
    (h : ∀ j < 32, (inertDifference d r A).coeff j =
      ∑ i ∈ Finset.range (n j), c (a j i)*T^i) :
    inertDifference d r A =
      ∑ j ∈ Finset.range 32, C (∑ i ∈ Finset.range (n j), c (a j i)*T^i) * X^j := by
  ext j
  by_cases hj : j < 32
  · rw [inert_sum_coeff _ _ _ (Finset.mem_range.mpr hj), h j hj]
  · rw [inertDifference_tail _ _ _ _ (by omega)]
    let b := fun k => ∑ i ∈ Finset.range (n k), c (a k i)*T^i
    have he (s : Finset ℕ) (hs : ∀ i ∈ s, i < 32) :
        (∑ i ∈ s, C (b i) * X^i).coeff j = 0 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have hji : j ≠ i := by have := hs i (Finset.mem_insert_self _ _); omega
        rw [Finset.sum_insert hi, coeff_add, ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))]
        simp [hji]
    exact (he (Finset.range 32) (fun _ hi => Finset.mem_range.mp hi)).symm

end Q494.Modular
