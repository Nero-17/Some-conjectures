import Mathlib

namespace Q494.Eta

open Filter Topology

private theorem eval_div_top (P : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    P.eval z / z ^ P.natDegree =
      (∑ i ∈ Finset.range P.natDegree, P.coeff i * (z⁻¹) ^ (P.natDegree - i)) +
        P.leadingCoeff := by
  have h := congrArg (Polynomial.evalRingHom z) P.as_sum_range_C_mul_X_pow
  simp only [map_sum, map_mul, map_pow] at h
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [h, Finset.sum_range_succ, add_div, Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := (Finset.mem_range.mp hi).le
    rw [inv_pow, mul_div_assoc, ← one_div]
    congr 1
    rw [div_eq_div_iff (pow_ne_zero _ hz) (pow_ne_zero _ hz),
      ← pow_add, Nat.add_sub_of_le hi', one_mul]
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hz)] <;> rfl

/-- Bounded pole order at a cusp bounds the degree in its coordinate. -/
theorem pole_natDegree_le_four {M ι : Type*} {l : Filter ι} [NeBot l]
    (X : M → ℂ) (τ : ι → M) (P : Polynomial ℂ) {c : ℂ}
    (hx : Tendsto (fun i => (X (τ i))⁻¹) l (𝓝 0))
    (hne : ∀ᶠ i in l, X (τ i) ≠ 0)
    (hp : Tendsto (fun i => P.eval (X (τ i)) / X (τ i)^4) l (𝓝 c)) :
    P.natDegree ≤ 4 := by
  by_contra! hdeg
  have hn : P ≠ 0 := by
    intro h
    simp [h] at hdeg
  have hzero : Tendsto (fun i => P.eval (X (τ i)) / X (τ i)^P.natDegree)
      l (𝓝 0) := by
    have h := hp.mul (hx.pow (P.natDegree - 4))
    rw [zero_pow (by omega : P.natDegree - 4 ≠ 0), mul_zero] at h
    apply h.congr'
    filter_upwards [] with i
    simp only [inv_pow, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_add,
      Nat.add_sub_of_le hdeg.le]
  let f : ℂ → ℂ := fun z =>
    (∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ (P.natDegree - i)) +
      P.leadingCoeff
  have hf : Continuous f := by unfold f; fun_prop
  have hf0 : f 0 = P.leadingCoeff := by
    unfold f
    rw [Finset.sum_eq_zero, zero_add]
    intro i hi'
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi')).ne', mul_zero]
  have ht : Tendsto (fun i => P.eval (X (τ i)) / X (τ i)^P.natDegree)
      l (𝓝 P.leadingCoeff) := by
    have h := (hf.tendsto 0).comp hx
    rw [hf0] at h
    apply h.congr'
    filter_upwards [hne] with i hzi
    exact (eval_div_top P hzi).symm
  exact (Polynomial.leadingCoeff_ne_zero.mpr hn) (tendsto_nhds_unique ht hzero)

end Q494.Eta
