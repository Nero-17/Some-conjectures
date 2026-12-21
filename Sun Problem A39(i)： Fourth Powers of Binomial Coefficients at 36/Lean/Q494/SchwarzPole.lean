import Q494.SchwarzMobius

namespace Q494

section
variable {K : Type*} [Field K] [CharZero K] (D : K →+ K)
    (mul : ∀ x y, D (x * y) = D x * y + x * D y)

include mul

private theorem poleQuotientD (x y : K) (hy : y ≠ 0) :
    D (x / y) = (D x * y - x * D y) / y ^ 2 := by
  have h := mul (x / y) y
  rw [div_mul_cancel₀ _ hy] at h
  rw [h]
  field_simp
  <;> ring

private theorem poleSchwarzLog (x : K) (hx : D x ≠ 0) :
    schwarzMob D x = D (D (D x) / D x) - (D (D x) / D x)^2 / 2 := by
  rw [schwarzMob, poleQuotientD D mul _ _ hx]
  field_simp
  <;> ring

theorem schwarz_pole (y t r u : K) (hy : D y ≠ 0) (ht : t ≠ 0)
    (dt : D t = 1) (dr : D r = 0)
    (h : D (D y) / D y = (r - 1) / t + u) :
    schwarzMob D y = (1 - r ^ 2) / (2 * t ^ 2) - (r - 1) * u / t +
      D u - u ^ 2 / 2 := by
  have d1 : D 1 = 0 := by
    have e := mul 1 1
    simp only [one_mul, mul_one] at e
    exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← e, add_zero])
  rw [poleSchwarzLog D mul y hy, h, map_add, poleQuotientD D mul _ _ ht,
    map_sub, dr, d1, dt]
  field_simp
  <;> ring

end

theorem schwarz_pole_coefficients {K : Type*} [Field K] [CharZero K] :
    (1 - (0 : K) ^ 2) / 2 = 1 / 2 ∧
    (1 - (1 / 2 : K) ^ 2) / 2 = 3 / 8 ∧
    (1 - (1 / 4 : K) ^ 2) / 2 = 15 / 32 := by
  constructor
  · ring
  constructor <;> field_simp <;> ring

end Q494

