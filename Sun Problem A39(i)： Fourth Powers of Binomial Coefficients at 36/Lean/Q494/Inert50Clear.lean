import Q494.InertClear
import Q494.InertPoly

namespace Q494.Modular
open Polynomial

theorem inert_poly_of_clear (k : ℕ) (N D Θ : ℂ → ℂ)
    (hD : ∀ z : ℂ, 0 < z.im → Eta.actualX z ≠ 0 → Θ z ≠ 0 →
      D z = Eta.actualX z / Θ z)
    (h : ∀ j : ℕ, j ≤ 32 → ∃ P : Polynomial ℂ, P.natDegree ≤ k*32 ∧
      ∀ z : ℂ, 0 < z.im → Eta.actualX z ≠ 0 → Θ z ≠ 0 →
        inertClear k N D j z = P.eval (Eta.actualX z)) :
    ∃ P : Polynomial (Polynomial ℂ), ∀ z : ℂ, 0 < z.im →
      Eta.actualX z ≠ 0 → Θ z ≠ 0 →
      (∏ i, (C ((31 : ℂ)^k) * X -
        C ((31 : ℂ)^k * (slashEven k N (hecke 31 i) z / Θ z ^ k)))) =
        P.map (eval₂RingHom (RingHom.id ℂ) (1 / Eta.actualX z)) := by
  apply inert_poly_of_coeff (k*32) Eta.actualX Θ ((31 : ℂ)^k)
    (fun i z => (31 : ℂ)^k * (slashEven k N (hecke 31 i) z / Θ z ^ k))
  intro j
  by_cases hj : j ≤ 32
  · obtain ⟨P, hp, he⟩ := h j hj
    refine ⟨P, hp, ?_⟩
    intro z hz hx ht
    rw [← he z hz hx ht, inertClear_coeff k N D j z (Θ z) ht hj (hD z hz hx ht),
      mul_comm]
  · refine ⟨0, by simp, ?_⟩
    intro z _ _ _
    let F := fun i : Option (ZMod 31) => C ((31 : ℂ)^k) * X -
      C ((31 : ℂ)^k * (slashEven k N (hecke 31 i) z / Θ z ^ k))
    have hd : (∏ i, F i).natDegree ≤ 32 := by
      refine (natDegree_prod_le Finset.univ F).trans ?_
      calc
        _ ≤ ∑ _i : Option (ZMod 31), (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro i _
          unfold F
          refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · exact natDegree_mul_le.trans (by simp)
          · rw [natDegree_C]
            exact Nat.zero_le _
        _ = 32 := by simp [Fintype.card_option, ZMod.card]
    change Eta.actualX z ^ (k*32) * (∏ i, F i).coeff j = _
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (lt_of_not_ge hj)),
      mul_zero, eval_zero]

end Q494.Modular
