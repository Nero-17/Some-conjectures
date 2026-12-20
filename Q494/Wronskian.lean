import Mathlib

namespace Q494

theorem wronskian_double {R K : Type*} [CommRing R] [Field K]
    (θ : R →+ R) (leibniz : ∀ x y, θ (x * y) = θ x * y + x * θ y)
    (atPoint : R →+* K) (A B D : R) (p : ℕ)
    (W : A ^ 2 + A * θ B - B * θ A = A * D ^ ((p - 1) / 2))
    (hA : atPoint A = 0) (hA1 : atPoint (θ A) = 0)
    (hA2 : atPoint (θ (θ A)) ≠ 0) :
    atPoint B = 0 ∧ atPoint (θ B) = -(atPoint D ^ ((p - 1) / 2)) := by
  rw [pow_two] at W
  have first := congrArg θ W
  simp only [map_sub, map_add, leibniz] at first
  have hB : atPoint B = 0 := by
    have evaluated := congrArg atPoint first
    simp only [map_sub, map_add, map_mul, hA, hA1, zero_mul, mul_zero,
      zero_add, add_zero, zero_sub, neg_eq_zero] at evaluated
    exact (mul_eq_zero.mp evaluated).resolve_right hA2
  refine ⟨hB, ?_⟩
  have second := congrArg θ first
  simp only [map_sub, map_add, leibniz] at second
  have evaluated := congrArg atPoint second
  simp only [map_sub, map_add, map_mul, map_pow, hA, hA1, hB, zero_mul,
    mul_zero, zero_add, add_zero] at evaluated
  apply mul_left_cancel₀ hA2
  linear_combination -evaluated

end Q494
