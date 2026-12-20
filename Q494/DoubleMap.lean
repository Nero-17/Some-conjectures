import Q494.DoubleCast
import Q494.DoublePE

namespace Q494
open Polynomial

noncomputable def doubleTheta (p : ℕ) : (ZMod p)[X] →+ (ZMod p)[X] where
  toFun A := X * derivative A
  map_zero' := by simp
  map_add' A B := by simp [mul_add]

theorem doubleTheta_mul (p : ℕ) (A B : (ZMod p)[X]) :
    doubleTheta p (A * B) = doubleTheta p A * B + A * doubleTheta p B := by
  change X * derivative (A * B) = X * derivative A * B + A * (X * derivative B)
  rw [derivative_mul]
  ring

theorem doubleTheta_map (p : ℕ) (A : ℤ[X]) :
    doubleTheta p (A.map (Int.castRingHom (ZMod p))) =
      (franelEuler A).map (Int.castRingHom (ZMod p)) := by
  change X * derivative (A.map (Int.castRingHom (ZMod p))) =
    (X * derivative A).map (Int.castRingHom (ZMod p))
  rw [Polynomial.map_mul, map_X, derivative_map]

theorem double_map_eval (p : ℕ) (a : ZMod (p^2)) (A : ℤ[X]) :
    (A.map (Int.castRingHom (ZMod p))).eval (doubleRed p a) =
      doubleRed p (doubleEval a A) := by
  induction A using Polynomial.induction_on' with
  | add A B hA hB =>
    rw [Polynomial.map_add, eval_add, hA, hB, map_add, map_add]
  | monomial n z =>
    rw [← C_mul_X_pow_eq_monomial, show C z = (z : ℤ[X]) by simp]
    simp [doubleEval_X]

end Q494
