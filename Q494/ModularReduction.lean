import Mathlib

namespace Q494.Modular

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A product of finite-branch factors agrees with the pure power modulo
the common scalar. This computation takes place before cusp descent. -/
theorem finite_branch_product {ι : Type*} (I : Finset ι) (b : ι → R) (d : R) :
    C d ∣ (∏ i ∈ I, (X - C (d * b i))) - (X : R[X]) ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ, map_mul]
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨X * Q - C (b i) * (∏ j ∈ I, (X - C (d * b j))), ?_⟩
    linear_combination X * hQ

theorem finite_branch_sum {ι : Type*} [Fintype ι] (b : ι → R) (d : R) :
    (∑ i, d * b i) = d * ∑ i, b i := (Finset.mul_sum _ _ _).symm

/-- The infinity branch contributes the sole term surviving beyond the
leading power and the trace. -/
theorem cusp_product_divisibility {p : ℕ} [Fact p.Prime]
    (x : R) (b : ZMod p → R) (d : R) :
    C d ∣ (X - C x) * (∏ i, (X - C (d * b i))) -
      ((X : R[X]) ^ (p+1) - C (x + ∑ i, d * b i) * X^p) := by
  have h := finite_branch_product Finset.univ b d
  rw [Finset.card_univ, ZMod.card] at h
  obtain ⟨Q,hQ⟩ := h
  rw [finite_branch_sum, map_add, map_mul, pow_succ]
  refine ⟨(X - C x) * Q + C (∑ i, b i) * X^p, ?_⟩
  linear_combination (X - C x) * hQ

/-- Applies to the polynomial after descent, even if its individual roots
are not defined in the coefficient ring. -/
theorem descended_polynomial_reduction {p : ℕ} (f : R →+* S) (P : R[X]) (T : R)
    (hd : f ((p : R)^2) = 0)
    (h : C ((p : R)^2) ∣ P - (X^(p+1) - C T * X^p)) :
    P.map f = X^(p+1) - C (f T) * X^p := by
  obtain ⟨Q,hQ⟩ := h
  have e := congrArg (Polynomial.map f) hQ
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, hd, map_zero, zero_mul, sub_eq_zero] using e

theorem hecke_polynomial_reduction {p : ℕ} [Fact p.Prime] (f : R →+* S)
    (roots : Option (ZMod p) → R) (hd : f ((p : R)^2) = 0)
    (h : ∀ i, (p : R)^2 ∣ roots (some i)) :
    Polynomial.map f (∏ i, (X - C (roots i))) =
      X^(p+1) - C (f (∑ i, roots i)) * X^p := by
  choose b hb using h
  apply descended_polynomial_reduction f _ _ hd
  rw [Fintype.prod_option, Fintype.sum_option]
  simp_rw [hb]
  exact cusp_product_divisibility _ _ _

end Q494.Modular
