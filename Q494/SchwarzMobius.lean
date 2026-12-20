import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Q494

section
variable {K : Type*} [Field K] [CharZero K] (D : K →+ K)
    (mul : ∀ x y, D (x * y) = D x * y + x * D y)

noncomputable def schwarzMob (x : K) : K :=
  D (D (D x)) / D x - 3 * (D (D x) / D x) ^ 2 / 2

include mul

private theorem quotientD (x y : K) (hy : y ≠ 0) :
    D (x / y) = (D x * y - x * D y) / y ^ 2 := by
  have h := mul (x / y) y
  rw [div_mul_cancel₀ _ hy] at h
  rw [h]
  field_simp
  <;> ring

private theorem schwarzLog (x : K) (hx : D x ≠ 0) :
    schwarzMob D x = D (D (D x) / D x) - (D (D x) / D x)^2 / 2 := by
  rw [schwarzMob, quotientD D mul _ _ hx]
  field_simp
  <;> ring

theorem schwarz_mobius (a b c d x : K)
    (ha : D a = 0) (hb : D b = 0) (hc : D c = 0) (hd : D d = 0)
    (hdet : a * d - b * c ≠ 0) (hx : D x ≠ 0) (h : c * x + d ≠ 0) :
    schwarzMob D ((a * x + b) / (c * x + d)) = schwarzMob D x := by
  let y := (a * x + b) / (c * x + d)
  have first : D y = (a * d - b * c) * D x / (c * x + d)^2 := by
    unfold y
    rw [quotientD D mul _ _ h]
    simp only [map_add, mul, ha, hb, hc, hd]
    ring
  have hy : D y ≠ 0 := by
    rw [first]
    exact div_ne_zero (mul_ne_zero hdet hx) (pow_ne_zero _ h)
  have ratio : D (D y) / D y =
      D (D x) / D x - (c * D x / (c * x + d) + c * D x / (c * x + d)) := by
    rw [first, quotientD D mul _ _ (pow_ne_zero 2 h)]
    simp only [pow_two, map_add, map_sub, mul, ha, hb, hc, hd,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero]
    field_simp
    <;> ring
  change schwarzMob D y = _
  rw [schwarzLog D mul y hy, schwarzLog D mul x hx, ratio, map_sub, map_add,
    quotientD D mul _ _ h]
  simp only [mul, map_add, hc, hd, zero_mul, zero_add, add_zero]
  field_simp
  <;> ring

end
end Q494
