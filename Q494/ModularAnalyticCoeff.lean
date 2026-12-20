import Mathlib

namespace Q494.Modular
open Polynomial

theorem analytic_product_coeff {ι : Type*} [Fintype ι]
    (x : ℂ → ℂ) (b : ι → ℂ → ℂ) (z : ℂ)
    (hx : AnalyticAt ℂ x z) (hb : ∀ i, AnalyticAt ℂ (b i) z) :
    ∀ j : ℕ, AnalyticAt ℂ
      (fun w => (∏ i, (C (x w) * X - C (b i w))).coeff j) z := by
  classical
  suffices h : ∀ s : Finset ι, ∀ j : ℕ, AnalyticAt ℂ
      (fun w => (∏ i ∈ s, (C (x w) * X - C (b i w))).coeff j) z from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | @insert i s hi ih =>
    intro j
    simp only [Finset.prod_insert hi, sub_mul, mul_assoc, coeff_sub, coeff_C_mul]
    cases j with
    | zero =>
      simp only [coeff_X_mul_zero, mul_zero, zero_sub]
      exact ((hb i).mul (ih 0)).neg
    | succ k =>
      simp only [coeff_X_mul]
      exact (hx.mul (ih k)).sub ((hb i).mul (ih (k + 1)))

end Q494.Modular
