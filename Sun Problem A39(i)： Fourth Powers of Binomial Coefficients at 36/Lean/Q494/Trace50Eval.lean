import Q494.SchwarzDen
import Q494.CuspSubst

namespace Q494
open PowerSeries

theorem trace50_eval {L : Type*} [Field L] (ι : PowerSeries ℂ →+* L)
    (P : Polynomial ℂ) :
    ι (P : PowerSeries ℂ) = P.eval₂ (ι.comp C) (ι X) :=
  (schwarz_eval_cusp ι P).symm

theorem trace50_subst (q B : PowerSeries ℂ) (hq : constantCoeff q = 0)
    (ht : subst q (X*B) = X) (P : Polynomial ℂ) :
    subst q (P.eval₂ C (X*B)) = (P : PowerSeries ℂ) := by
  have hc (a : ℂ) : cuspSubst q hq (C a) = C a :=
    (PowerSeries.substAlgHom (R := ℂ)
      (PowerSeries.HasSubst.of_constantCoeff_zero hq)).commutes a
  have hx : cuspSubst q hq (X*B) = X := (cuspSubst_apply q hq _).trans ht
  rw [← cuspSubst_apply q hq]
  induction P using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [Polynomial.eval₂_add, map_add, hp, hr, Polynomial.coe_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      map_mul, map_pow, hc, hx]
    simp

end Q494
