import Mathlib

namespace Q494.Modular
open Polynomial

theorem clear_product_coeff {R ι : Type*} [CommRing R] [Fintype ι]
    (x : R) (r : ι → R) (j : ℕ) :
    x ^ Fintype.card ι * (∏ i, (X - C (r i))).coeff j =
      (∏ i, (C x * X - C (x * r i))).coeff j := by
  have h (i : ι) : C x * X - C (x * r i) = C x * (X - C (r i)) := by
    rw [map_mul, mul_sub]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← map_pow, coeff_C_mul]

end Q494.Modular
