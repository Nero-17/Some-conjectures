import Q494.SchwarzChain
import Mathlib.Tactic.NormNum

namespace Q494
section
variable {K : Type*} [Field K] [CharZero K] (D E : K →+ K)
    (mulD : ∀ x y, D (x * y) = D x * y + x * D y)
    (mulE : ∀ x y, E (x * y) = E x * y + x * E y)

include mulD in
private theorem branch_one : D 1 = 0 := by
  have h := mulD 1 1
  simp only [one_mul, mul_one] at h
  exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← h, add_zero])

include mulD mulE

theorem schwarz_branch_two (a w z : K) (ha : D a = 0) (dw : D w = 1)
    (hw : w ≠ 0) (hz : E z ≠ 0)
    (chain : ∀ x, D x = D (a + w^2) * E x) :
    w^2 * schwarzMob D z = w^2 * schwarzMob E z * D (a + w^2)^2 +
      (1 - (2 : K)^2) / 2 := by
  have ht : D (a + w^2) ≠ 0 := by
    rw [show D (a + w^2) = 2 * w by
      simp only [pow_two, map_add, mulD, ha, dw]
      ring]
    exact mul_ne_zero (by norm_num) hw
  have hs : w^2 * schwarzMob D (a + w^2) = (1 - (2 : K)^2) / 2 := by
    simp only [schwarzMob, pow_two, map_add, mulD, ha, dw, branch_one D mulD,
      map_zero, one_mul, mul_one, zero_add, add_zero]
    rw [← two_mul w]
    field_simp
    <;> ring
  rw [schwarz_chain D E mulD mulE _ _ chain ht hz, mul_add, hs, mul_assoc]

theorem schwarz_branch_neg_four (w z : K) (dw : D w = 1)
    (hw : w ≠ 0) (hz : E z ≠ 0)
    (chain : ∀ x, D x = D ((w^4)⁻¹) * E x) :
    w^2 * schwarzMob D z = w^2 * schwarzMob E z * D ((w^4)⁻¹)^2 +
      (1 - (-4 : K)^2) / 2 := by
  have hp : D (w^4) ≠ 0 := by
    rw [show D (w^4) = 4 * w^3 by
      simp only [show w^4 = w*w*w*w by ring, mulD, dw]
      ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hw)
  have ht : D ((w^4)⁻¹) ≠ 0 := by
    intro h
    have e := mulD ((w^4)⁻¹) (w^4)
    rw [inv_mul_cancel₀ (pow_ne_zero 4 hw), branch_one D mulD, h,
      zero_mul, zero_add] at e
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero 4 hw)) hp e.symm
  have hi := schwarz_mobius D mulD 0 1 1 0 (w^4) (map_zero D)
    (branch_one D mulD) (branch_one D mulD) (map_zero D)
    (by norm_num) hp (by simpa using pow_ne_zero 4 hw)
  simp only [zero_mul, zero_add, one_mul, add_zero, one_div] at hi
  have hs : w^2 * schwarzMob D ((w^4)⁻¹) = (1 - (-4 : K)^2) / 2 := by
    rw [hi]
    simp only [schwarzMob, show w^4 = w*w*w*w by ring, map_add, mulD,
      dw, branch_one D mulD, map_zero, one_mul, mul_one, zero_mul,
      mul_zero, zero_add, add_zero]
    ring_nf
    <;> field_simp
    <;> ring
  rw [schwarz_chain D E mulD mulE _ _ chain ht hz, mul_add, hs, mul_assoc]

end
end Q494
