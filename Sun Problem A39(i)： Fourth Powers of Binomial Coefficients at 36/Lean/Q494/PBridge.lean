import Q494.PEuler
import Q494.PPoly
import Q494.PTail
import Q494.Invariant

namespace Q494
open Polynomial

theorem franelL_coeff (A : ℤ[X]) (k : ℕ) :
    (franelL franelEuler X A).coeff k = franelLCoeff A.coeff k := by
  unfold franelL
  rw [mul_assoc (2 : ℤ[X]) X, mul_assoc (4 : ℤ[X]) (X^2), pow_two X,
    mul_assoc X X]
  have h2 : (2 : ℤ[X]) = C 2 := by simp
  have h4 : (4 : ℤ[X]) = C 4 := by simp
  have h5 : (5 : ℤ[X]) = C 5 := by simp
  have h6 : (6 : ℤ[X]) = C 6 := by simp
  have h9 : (9 : ℤ[X]) = C 9 := by simp
  have h15 : (15 : ℤ[X]) = C 15 := by simp
  have h16 : (16 : ℤ[X]) = C 16 := by simp
  have h47 : (47 : ℤ[X]) = C 47 := by simp
  have h48 : (48 : ℤ[X]) = C 48 := by simp
  match k with
  | 0 | 1 | _+2 =>
    simp only [h2, h4, h5, h6, h9, h15, h16, h47, h48, coeff_sub, coeff_add,
      coeff_C_mul, coeff_X_mul, coeff_X_mul_zero, franelEuler_coeff, franelLCoeff,
      Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat] <;> ring

theorem franelLA_coeff (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (franelL franelEuler X (franelA p)).coeff k =
      if k = p then -(p : ℤ)^3 * franelFourth p
      else if k = p+1 then -4*(p : ℤ)*(16*(p : ℤ)^2-1)*franelFourth (p-1)
      else 0 := by
  rw [franelL_coeff, show (franelA p).coeff = _ from funext (franelA_coeff p)]
  exact franelLCoeff_truncated p hp.two_le k

theorem franelLA_dvd (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (p : ℤ)^2 ∣ (franelL franelEuler X (franelA p)).coeff k := by
  rw [franelL_coeff, show (franelA p).coeff = _ from funext (franelA_coeff p)]
  exact franelLCoeff_truncated_dvd p hp k

theorem franelEA_derivative (p k : ℕ) :
    (k : ℤ)*(franelE franelEuler X (franelA p)).coeff k =
      (2*franelA p*franelL franelEuler X (franelA p)).coeff k := by
  rw [← franelEuler_coeff,
    franelE_derivative franelEuler franelEuler_mul X (franelA p) franelEuler_X]

end Q494
