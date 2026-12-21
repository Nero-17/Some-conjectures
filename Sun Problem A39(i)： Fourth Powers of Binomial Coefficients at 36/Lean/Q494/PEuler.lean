import Mathlib

namespace Q494

open Polynomial

noncomputable def franelEuler : ℤ[X] →+ ℤ[X] where
  toFun A := X * derivative A
  map_zero' := by simp
  map_add' A B := by simp [mul_add]

theorem franelEuler_coeff (A : ℤ[X]) (n : ℕ) :
    (franelEuler A).coeff n = (n : ℤ) * A.coeff n := by
  change (X * derivative A).coeff n = _
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem franelEuler_mul (A B : ℤ[X]) :
    franelEuler (A * B) = franelEuler A * B + A * franelEuler B := by
  change X * derivative (A * B) = X * derivative A * B + A * (X * derivative B)
  rw [derivative_mul]
  ring

theorem franelEuler_X : franelEuler X = X := by
  change X * derivative (X : ℤ[X]) = X
  simp

end Q494
