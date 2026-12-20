import Mathlib

namespace Q494.Modular
open Polynomial

private theorem cm_top_coeffs {ι : Type*} (r : ι → ℂ) (s : Finset ι) :
    (∏ i ∈ s, (X - C (r i))).natDegree = s.card ∧
    (∏ i ∈ s, (X - C (r i))).coeff s.card = 1 ∧
    ∀ n, s.card = n + 1 →
      (∏ i ∈ s, (X - C (r i))).coeff n = -(∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hd, ht, hn⟩ := ih
    let P := ∏ j ∈ s, (X - C (r j))
    have hP : P ≠ 0 := by
      intro e
      change P.coeff s.card = 1 at ht
      simp [e] at ht
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    change ((X - C (r i)) * P).natDegree = s.card + 1 ∧
      ((X - C (r i)) * P).coeff (s.card + 1) = 1 ∧
      ∀ n, s.card + 1 = n + 1 →
        ((X - C (r i)) * P).coeff n = -(r i + ∑ j ∈ s, r j)
    change P.natDegree = s.card at hd
    change P.coeff s.card = 1 at ht
    constructor
    · rw [natDegree_mul (X_sub_C_ne_zero _) hP, natDegree_X_sub_C, hd, Nat.add_comm]
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, ht,
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < s.card + 1 by omega)]
    refine ⟨by simp, ?_⟩
    intro n he
    have hc := Nat.succ.inj he
    rw [coeff_sub, coeff_C_mul, ← hc, ht]
    cases hcard : s.card with
    | zero =>
      have es := Finset.card_eq_zero.mp hcard
      simp [es]
    | succ m =>
      have hnext : P.coeff m = -(∑ j ∈ s, r j) := hn m hcard
      rw [coeff_X_mul, hnext]
      ring

theorem cm_product_coefficients {p : ℕ} [NeZero p]
    (r : Option (ZMod p) → ℂ) (L : ℕ → ℂ) (T : ℂ)
    (hl : ∀ j < p, (∏ i, (X - C (r i))).coeff j = L j)
    (ht : (∑ i, r i) = T) :
    (∏ i, (X - C (r i))) = X ^ (p + 1) - C T * X ^ p +
      ∑ j ∈ Finset.range p, C (L j) * X ^ j := by
  obtain ⟨hd, hm, hn⟩ := cm_top_coeffs r Finset.univ
  rw [Finset.card_univ, Fintype.card_option, ZMod.card] at hd hm hn
  have he := hn p rfl
  rw [ht] at he
  have hsum := (∏ i, (X - C (r i))).as_sum_range_C_mul_X_pow
  rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hm, he] at hsum
  have low : (∑ j ∈ Finset.range p, C ((∏ i, (X - C (r i))).coeff j) * X ^ j) =
      ∑ j ∈ Finset.range p, C (L j) * X ^ j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hl j (Finset.mem_range.mp hj)]
  rw [low, map_neg, map_one] at hsum
  exact hsum.trans (by ring)

end Q494.Modular
