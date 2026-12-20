import Q494.Invariant

namespace Q494
open PowerSeries

variable {K : Type*} [Field K]

noncomputable def schwarzEuler : PowerSeries K →+ PowerSeries K where
  toFun F := X * derivative K F
  map_zero' := by simp
  map_add' F G := by simp [mul_add]

theorem schwarz_X_coeff (F : PowerSeries K) (n : ℕ) :
    coeff (n+1) (X*F) = coeff n F := by simp

theorem schwarz_X_zero (F : PowerSeries K) :
    coeff 0 (X*F) = 0 := by simp

theorem schwarzEuler_coeff (F : PowerSeries K) (n : ℕ) :
    coeff n (schwarzEuler F) = (n : K)*coeff n F := by
  change coeff n (X * derivative K F) = _
  cases n with
  | zero => simp
  | succ n =>
    rw [schwarz_X_coeff, coeff_derivative]
    push_cast
    ring

theorem schwarz_ordinary (F : PowerSeries K) (h : franelL schwarzEuler X F = 0) :
    coeff 1 F - 2*coeff 0 F = 0 ∧
    ∀ n : ℕ, ((n : K)+2)^3 * coeff (n+2) F -
      2*(2*((n : K)+2)-1)*(3*((n : K)+2)^2-3*((n : K)+2)+1) * coeff (n+1) F -
      4*((n : K)+1)*(4*((n : K)+2)-5)*(4*((n : K)+2)-3)*coeff n F = 0 := by
  unfold franelL at h
  rw [mul_assoc (2 : PowerSeries K) X, mul_assoc (4 : PowerSeries K) (X^2),
    pow_two X, mul_assoc X X] at h
  have h2 : (2 : PowerSeries K) = C 2 := by rw [map_ofNat]
  have h4 : (4 : PowerSeries K) = C 4 := by rw [map_ofNat]
  have h5 : (5 : PowerSeries K) = C 5 := by rw [map_ofNat]
  have h6 : (6 : PowerSeries K) = C 6 := by rw [map_ofNat]
  have h9 : (9 : PowerSeries K) = C 9 := by rw [map_ofNat]
  have h15 : (15 : PowerSeries K) = C 15 := by rw [map_ofNat]
  have h16 : (16 : PowerSeries K) = C 16 := by rw [map_ofNat]
  have h47 : (47 : PowerSeries K) = C 47 := by rw [map_ofNat]
  have h48 : (48 : PowerSeries K) = C 48 := by rw [map_ofNat]
  constructor
  · have e := congrArg (coeff 1) h
    simp only [h2, h4, h5, h6, h9, h15, h16, h47, h48, map_sub, map_add, map_zero,
      coeff_C_mul, schwarz_X_coeff, schwarz_X_zero, schwarzEuler_coeff,
      Nat.cast_zero, Nat.cast_one] at e
    linear_combination e
  · intro n
    have e := congrArg (coeff (n+2)) h
    simp only [h2, h4, h5, h6, h9, h15, h16, h47, h48, map_sub, map_add, map_zero,
      coeff_C_mul, schwarz_X_coeff, schwarzEuler_coeff,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at e
    linear_combination e

end Q494
