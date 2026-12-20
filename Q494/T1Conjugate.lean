import Mathlib

namespace Q494

variable {R : Type*} [CommRing R]

private theorem cm_cancel_unit {u a b : R} (hu : IsUnit u) (h : u * a = u * b) :
    a = b := by
  obtain ⟨v, rfl⟩ := hu
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using
    congrArg (fun z : R => (↑(v⁻¹) : R) * z) h

/-- Work in the residue ring modulo p², choosing the unit conjugate. -/
theorem cm_conjugate_square {p g x y r : R} (hp : p ^ 2 = 0)
    (hr : r ^ 2 = -30) (hn : g ^ 2 * x ^ 2 + 30 * y ^ 2 = g * p)
    (hu : IsUnit (g * x + y * r)) :
    (g * x - y * r) ^ 2 = 0 ∧ (g * x + y * r) ^ 2 = g * (4 * g * x ^ 2 - 2 * p) := by
  have hprod : (g * x + y * r) * (g * x - y * r) = g * p := by
    linear_combination hn - y ^ 2 * hr
  have hz : (g * x - y * r) ^ 2 = 0 := by
    apply cm_cancel_unit (hu.pow 2)
    rw [← mul_pow, hprod, mul_pow, hp, mul_zero, mul_zero]
  refine ⟨hz, ?_⟩
  linear_combination -hz - 2 * hprod

/-- Division by a unit is written as multiplication by its inverse. -/
theorem cm_chi_unit_value {p x y r χ : R} (g : Rˣ) (hp : p ^ 2 = 0)
    (hr : r ^ 2 = -30) (hn : (g : R) ^ 2 * x ^ 2 + 30 * y ^ 2 = (g : R) * p)
    (hu : IsUnit ((g : R) * x + y * r)) :
    χ * ((g : R) * x + y * r) ^ 2 * (↑(g⁻¹) : R) =
      χ * (4 * (g : R) * x ^ 2 - 2 * p) := by
  rw [(cm_conjugate_square hp hr hn hu).2]
  calc
    _ = χ * (4 * (g : R) * x ^ 2 - 2 * p) * ((g : R) * (↑(g⁻¹) : R)) := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]

/-- The lower coefficients of the monic trace equation vanish modulo p². -/
theorem cm_trace_from_unit_root {p z T : R} (hp : p ^ 2 = 0) (hz : IsUnit z)
    (n : ℕ) (c : Fin n → R) (hc : ∀ i, p ^ 2 ∣ c i)
    (he : z ^ (n + 1) - T * z ^ n + ∑ i : Fin n, c i * z ^ i.val = 0) :
    T = z := by
  have hzero : ∀ i, c i = 0 := by
    intro i
    obtain ⟨w, hw⟩ := hc i
    rw [hw, hp, zero_mul]
  simp only [hzero, zero_mul, Finset.sum_const_zero, add_zero, sub_eq_zero] at he
  apply cm_cancel_unit (hz.pow n)
  rw [mul_comm _ T, ← he, pow_succ]

theorem cm_split_trace_from_polynomial {p x y r χ T : R} (g : Rˣ) (hp : p ^ 2 = 0)
    (hr : r ^ 2 = -30) (hn : (g : R) ^ 2 * x ^ 2 + 30 * y ^ 2 = (g : R) * p)
    (hu : IsUnit ((g : R) * x + y * r)) (hχ : IsUnit χ)
    (n : ℕ) (c : Fin n → R) (hc : ∀ i, p ^ 2 ∣ c i)
    (he : let z := χ * ((g : R) * x + y * r) ^ 2 * (↑(g⁻¹) : R)
          z ^ (n + 1) - T * z ^ n + ∑ i : Fin n, c i * z ^ i.val = 0) :
    T = χ * (4 * (g : R) * x ^ 2 - 2 * p) := by
  exact (cm_trace_from_unit_root hp ((hχ.mul (hu.pow 2)).mul (g⁻¹).isUnit)
    n c hc he).trans (cm_chi_unit_value g hp hr hn hu)

end Q494
