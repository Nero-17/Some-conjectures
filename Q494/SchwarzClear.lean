import Q494.SchwarzBranch

namespace Q494
section
variable {K : Type*} [Field K] [CharZero K] (D E : K →+ K)
    (mulD : ∀ x y, D (x * y) = D x * y + x * D y)
    (mulE : ∀ x y, E (x * y) = E x * y + x * E y)
include mulD mulE

theorem schwarz_clear_two (a w z : K) (P : K → K)
    (ha : D a = 0) (dw : D w = 1) (hw : w ≠ 0) (hz : E z ≠ 0)
    (chain : ∀ x, D x = D (a + w^2) * E x)
    (root : 1 - 12*a - 64*a^2 = 0)
    (hp : schwarzMob E z * ((a+w^2)*(1-12*(a+w^2)-64*(a+w^2)^2))^2 =
      P (a+w^2)) :
    8 * P (a+w^2) = (2 * (w^2 * schwarzMob D z) + 3) *
      ((a+w^2)*(-12-128*a-64*w^2))^2 := by
  have dt : D (a+w^2) = 2*w := by
    simp only [pow_two, map_add, mulD, ha, dw]
    ring
  have fac : 1-12*(a+w^2)-64*(a+w^2)^2 = w^2*(-12-128*a-64*w^2) := by
    linear_combination root
  rw [← hp, schwarz_branch_two D E mulD mulE a w z ha dw hw hz chain, dt, fac]
  ring

theorem schwarz_clear_neg_four (w z : K) (P : K → K)
    (dw : D w = 1) (hw : w ≠ 0) (hz : E z ≠ 0)
    (chain : ∀ x, D x = D ((w^4)⁻¹) * E x)
    (hp : schwarzMob E z * ((w^4)⁻¹*(1-12*(w^4)⁻¹-64*((w^4)⁻¹)^2))^2 =
      P ((w^4)⁻¹)) :
    32 * (w^16 * P ((w^4)⁻¹)) =
      (2 * (w^2 * schwarzMob D z) + 15) * (w^8-12*w^4-64)^2 := by
  have d1 : D 1 = 0 := by
    have h := mulD 1 1
    simp only [one_mul, mul_one] at h
    exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← h, add_zero])
  have dp : D (w^4) = 4*w^3 := by
    simp only [show w^4 = w*w*w*w by ring, mulD, dw]
    ring
  have dt : D ((w^4)⁻¹) = -4 / w^5 := by
    have h := mulD ((w^4)⁻¹) (w^4)
    rw [inv_mul_cancel₀ (pow_ne_zero 4 hw), d1, dp] at h
    apply mul_right_cancel₀ (pow_ne_zero 4 hw)
    rw [eq_neg_of_add_eq_zero_left h.symm]
    field_simp
    <;> ring
  rw [← hp, schwarz_branch_neg_four D E mulD mulE w z dw hw hz chain, dt]
  field_simp
  <;> ring

end
end Q494

