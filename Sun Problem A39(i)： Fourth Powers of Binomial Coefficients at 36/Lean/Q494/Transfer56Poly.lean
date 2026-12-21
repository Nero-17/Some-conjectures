import Q494.CuspParamInt

namespace Q494
open PowerSeries

theorem transfer56_poly (q t : PowerSeries ℂ) (hq : constantCoeff q = 0)
    (ht : subst q t = X) (P : Polynomial ℂ) :
    cuspSubst q hq (P.eval₂ C t) = (P : PowerSeries ℂ) := by
  have hc (a : ℂ) : cuspSubst q hq (C a) = C a :=
    (PowerSeries.substAlgHom (R := ℂ)
      (PowerSeries.HasSubst.of_constantCoeff_zero hq)).commutes a
  have h : cuspSubst q hq t = X := (cuspSubst_apply q hq _).trans ht
  induction P using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [Polynomial.eval₂_add, map_add, hp, hr, Polynomial.coe_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      map_mul, map_pow, hc, h]
    simp

end Q494
