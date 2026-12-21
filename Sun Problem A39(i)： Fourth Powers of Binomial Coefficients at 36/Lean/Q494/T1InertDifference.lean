import Mathlib

namespace Q494.Modular
open Polynomial

variable {D R : Type*} [CommRing D] [CommRing R]

noncomputable def inertDifference (d : D) (r : Option (ZMod 31) → D) (A : D) :
    Polynomial D :=
  (∏ i, (C d * X - C (r i))) - C (d^32) * (X - C A)^32

theorem inertDifference_map (f : D →+* R) (d : D) (r : Option (ZMod 31) → D) (A : D) :
    (inertDifference d r A).map f = inertDifference (f d) (fun i => f (r i)) (f A) := by
  have he : (∏ i, (C d * X - C (r i))).map f =
      ∏ i, (C (f d) * X - C (f (r i))) := by
    change (Polynomial.mapRingHom f) (∏ i, (C d * X - C (r i))) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    change Polynomial.map f _ = _
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_C]
  unfold inertDifference
  rw [Polynomial.map_sub, he, Polynomial.map_mul, Polynomial.map_C, map_pow,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

theorem inertDifference_specialize (f : D →+* R) (d : D)
    (r : Option (ZMod 31) → D) (A T : D) (c : ℂ →+* D)
    (a : ℕ → ℕ → ℂ) (n : ℕ → ℕ)
    (h : inertDifference d r A =
      ∑ j ∈ Finset.range 32, C (∑ i ∈ Finset.range (n j), c (a j i)*T^i) * X^j) :
    inertDifference (f d) (fun i => f (r i)) (f A) =
      ∑ j ∈ Finset.range 32, C (∑ i ∈ Finset.range (n j), f (c (a j i))*(f T)^i) * X^j := by
  rw [← inertDifference_map, h]
  change (Polynomial.mapRingHom f) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change Polynomial.map f _ = _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    map_sum]
  simp only [map_mul, map_pow]

theorem inert_sum_coeff (a : ℕ → D) (s : Finset ℕ) (j : ℕ) (hj : j ∈ s) :
    (∑ i ∈ s, C (a i) * X^i).coeff j = a j := by
  have he : (∑ i ∈ s, C (a i) * X^i).coeff j =
      ∑ i ∈ s, (C (a i) * X^i).coeff j := by
    clear hj
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, coeff_add, ih]
  rw [he, Finset.sum_eq_single_of_mem j hj]
  · simp [coeff_C_mul_X_pow]
  · intro i _ hi
    simp [coeff_C_mul_X_pow, hi, Ne.symm hi]

theorem inertDifference_cm (d : ℂ) (r : Option (ZMod 31) → ℂ) (A : ℂ) :
    inertDifference d (fun i => d*r i) A =
      C (d^32) * (∏ i, (X - C (r i))) - C (d^32) * (X - C A)^32 := by
  unfold inertDifference
  have he (i : Option (ZMod 31)) :
      C d * X - C (d*r i) = C d * (X - C (r i)) := by rw [map_mul, mul_sub]
  simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_option, ZMod.card, map_pow]

end Q494.Modular
