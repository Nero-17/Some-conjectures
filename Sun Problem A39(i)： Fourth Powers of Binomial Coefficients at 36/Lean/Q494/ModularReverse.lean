import Mathlib

namespace Q494.Modular
open Polynomial

variable {R ι : Type*} [CommRing R]

private theorem linear_product_tail (a b : ι → R) (s : Finset ι) (j : ℕ)
    (hj : s.card < j) :
    (∏ i ∈ s, (C (a i) - C (b i) * X)).coeff j = 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp at hj
    | succ k => simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hj
    cases j with
    | zero => omega
    | succ k =>
      rw [Finset.prod_insert hi, sub_mul, mul_assoc, coeff_sub, coeff_C_mul,
        coeff_C_mul, coeff_X_mul, ih (k+1) (by omega), ih k (by omega)]
      simp

private theorem reverse_finset_coeff (r : ι → R) (s : Finset ι) (j : ℕ)
    (hj : j ≤ s.card) :
    (∏ i ∈ s, (X - C (r i))).coeff j =
    (∏ i ∈ s, (1 - C (r i) * X)).coeff (s.card - j) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    have : j = 0 := by simpa using hj
    simp [this]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hj ⊢
    rw [Finset.prod_insert hi, Finset.prod_insert hi, sub_mul, sub_mul, one_mul,
      mul_assoc (C (r i)) X, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul]
    cases j with
    | zero =>
      have ht := linear_product_tail (fun _ : ι => (1 : R)) r s (s.card+1) (by omega)
      simp only [map_one] at ht
      rw [Nat.sub_zero, ht, coeff_X_mul, ih 0 (by omega), Nat.sub_zero]
      simp
    | succ k =>
      rw [coeff_X_mul, ih k (by omega)]
      by_cases hk : k = s.card
      · subst k
        have he : (∏ i ∈ s, (X - C (r i))).coeff (s.card+1) = 0 := by
          have ht := linear_product_tail (fun i => -r i) (fun _ : ι => (-1 : R))
            s (s.card+1) (by omega)
          have eq (i : ι) : C (-r i) - C (-1 : R) * X = X - C (r i) := by
            rw [map_neg, map_neg, map_one]
            ring
          simp only [eq] at ht
          exact ht
        simp [he]
      · have e : s.card + 1 - (k+1) = (s.card - (k+1)) + 1 := by omega
        rw [e, coeff_X_mul, ih (k+1) (by omega),
          show s.card - k = s.card - (k+1) + 1 by omega]

theorem reverse_product_coeff [Fintype ι] (r : ι → R) (j : ℕ)
    (hj : j ≤ Fintype.card ι) :
    (∏ i, (X - C (r i))).coeff j =
    (∏ i, (1 - C (r i) * X)).coeff (Fintype.card ι - j) := by
  simpa using reverse_finset_coeff r Finset.univ j (by simpa using hj)

end Q494.Modular
