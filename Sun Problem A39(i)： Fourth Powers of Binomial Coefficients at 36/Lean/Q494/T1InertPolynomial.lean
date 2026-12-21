import Q494.T1InertDegree
import Q494.T1InertSpecialize

namespace Q494.Modular
open Polynomial

theorem inertDifference_of_product {D : Type} [CommRing D]
    (p : ℕ) (r : Option (ZMod 31) → D) (T : D) (c : ℂ →+* D)
    (P : Polynomial (Polynomial ℂ))
    (h : (∏ i, (C ((31 : D)^(p-1))*X - C (r i))) =
      P.map (Polynomial.eval₂RingHom c T)) :
    ∃ (a : ℕ → ℕ → ℂ) (n : ℕ → ℕ), inertDifference (31^(p-1)) r (inertFranelValue p T) =
      ∑ j ∈ Finset.range 32, C (∑ i ∈ Finset.range (n j), c (a j i)*T^i) * X^j := by
  let e := Polynomial.eval₂RingHom c T
  let Q : Polynomial (Polynomial ℂ) :=
    P - C (((31 : Polynomial ℂ)^(p-1))^32) *
      (X - C (inertFranelValue p (X : Polynomial ℂ)))^32
  have he : Q.map e = inertDifference (31^(p-1)) r (inertFranelValue p T) := by
    unfold Q inertDifference
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_pow e, map_pow e,
      map_ofNat e, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, inertFranelValue_map, show e X = T by simp [e], h]
  refine ⟨fun j i => (Q.coeff j).coeff i, fun j => (Q.coeff j).natDegree + 1, ?_⟩
  apply inertDifference_of_coefficients
  intro j _
  rw [← he, Polynomial.coeff_map]
  have hs := congrArg e (Q.coeff j).as_sum_range_C_mul_X_pow
  rw [map_sum] at hs
  refine hs.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_pow]
  simp [e]

end Q494.Modular
