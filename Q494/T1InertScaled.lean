import Q494.T1InertKernel

namespace Q494.Modular
open Polynomial

variable {S : Subring ℂ} {K : Type} [Field K]

theorem inert_scaled_product (f : S →+* K)
    (roots : Option (ZMod 31) → PowerSeries S)
    (A d : PowerSeries S)
    (hr : ∀ i, PowerSeries.map f (roots i) = PowerSeries.map f A)
    (hd : PowerSeries.map f d = 1)
    (j : ℕ) :
    PowerSeries.map f (((∏ i, (C d * X - C (roots i))) -
      C (d^32) * (X - C A)^32).coeff j) = 0 := by
  let F := Polynomial.mapRingHom (PowerSeries.map f)
  have h (i : Option (ZMod 31)) :
      F (C d * X - C (roots i)) = X - C (PowerSeries.map f A) := by
    change Polynomial.map (PowerSeries.map f) _ = _
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_C, hd, map_one, one_mul, hr]
  have hp : F (∏ i, (C d * X - C (roots i))) = (X - C (PowerSeries.map f A))^32 := by
    rw [map_prod]
    simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_option, ZMod.card]
  rw [← Polynomial.coeff_map, Polynomial.map_sub]
  change (F (∏ i, (C d * X - C (roots i))) -
      Polynomial.map (PowerSeries.map f) (C (d^32) * (X - C A)^32)).coeff j = 0
  rw [hp, Polynomial.map_mul, Polynomial.map_C, map_pow, hd, one_pow, map_one,
    one_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    sub_self, coeff_zero]

theorem inert_scaled_cusp (f : S →+* K)
    (roots : Option (ZMod 31) → PowerSeries S)
    (A d : PowerSeries S)
    (hr : ∀ i, PowerSeries.map f (roots i) = PowerSeries.map f A)
    (hd : PowerSeries.map f d = 1)
    (u : PowerSeries ℤ) (hu : PowerSeries.constantCoeff u = 1)
    (a : ℕ → ℕ → ℂ) (N : ℕ → ℕ)
    (h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^31) = 0)
    (h : ∀ j ∈ Finset.range 32,
      cuspSubst (PowerSeries.X^31) h0 (∑ i ∈ Finset.range (N j),
        PowerSeries.C (a j i) * (PowerSeries.X *
          PowerSeries.map (Int.castRingHom ℂ) u)^i) =
      PowerSeries.map S.subtype (((∏ i, (C d * X - C (roots i))) -
        C (d^32) * (X - C A)^32).coeff j)) (x : S) :
    ∃ E : Polynomial S, E.map S.subtype = ∑ j ∈ Finset.range 32,
      C (∑ i ∈ Finset.range (N j), a j i * S.subtype x ^ i) * X^j ∧ E.map f = 0 := by
  apply inert_kernel_polynomial f
  intro j hj
  exact inert_kernel_eval f _ _ (inert_kernel_triangular f u hu _ _ _ h0
    (inert_scaled_product f roots A d hr hd j) (h j hj)) x

end Q494.Modular
