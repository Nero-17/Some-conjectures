import Q494.DoubleMap

namespace Q494
open Polynomial

section
variable (p : ℕ) (A B : (ZMod p)[X])
local notation "θ" => doubleTheta p

theorem jet50_deriv_one :
    θ (A^2 + A * θ B - B * θ A) =
      2 * A * θ A + A * θ (θ B) - B * θ (θ A) := by
  simp only [pow_two, map_add, map_sub, doubleTheta_mul]
  ring

theorem jet50_deriv_two :
    θ (θ (A^2 + A * θ B - B * θ A)) =
      2 * (θ A)^2 + 2 * A * θ (θ A) +
      θ A * θ (θ B) + A * θ (θ (θ B)) -
      θ B * θ (θ A) - B * θ (θ (θ A)) := by
  simp only [pow_two, map_add, map_sub, doubleTheta_mul]
  ring

theorem jet50_deriv_three :
    θ (θ (θ (A^2 + A * θ B - B * θ A))) =
      6 * θ A * θ (θ A) + 2 * A * θ (θ (θ A)) +
      2 * θ A * θ (θ (θ B)) + A * θ (θ (θ (θ B))) -
      2 * θ B * θ (θ (θ A)) - B * θ (θ (θ (θ A))) := by
  simp only [pow_two, map_add, map_sub, doubleTheta_mul]
  ring

theorem jet50_deriv_pow (n : ℕ) :
    θ (B^n) = (n : (ZMod p)[X]) * B^(n-1) * θ B := by
  have h : θ 1 = 0 := by
    have e := doubleTheta_mul p 1 1
    simp only [one_mul, mul_one] at e
    exact add_left_cancel (show θ 1 + θ 1 = θ 1 + 0 by rw [add_zero]; exact e.symm)
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [pow_succ, doubleTheta_mul, ih, Nat.cast_succ, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring

theorem jet50_deriv_product (n : ℕ) :
    θ (A * B^n) = θ A * B^n + A * ((n : (ZMod p)[X]) * B^(n-1) * θ B) := by
  rw [doubleTheta_mul, jet50_deriv_pow]

end
end Q494
