import Q494.SunReverse
namespace Q494.Modular
open Polynomial
theorem inert_poly_of_coeff (d : ℕ) (x Θ : ℂ → ℂ) (a : ℂ)
    (b : Option (ZMod 31) → ℂ → ℂ)
    (h : ∀ j : ℕ, ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧
      ∀ z : ℂ, 0 < z.im → x z ≠ 0 → Θ z ≠ 0 →
        x z ^ d * (∏ i, (C a * X - C (b i z))).coeff j = P.eval (x z)) :
    ∃ P : Polynomial (Polynomial ℂ), ∀ z : ℂ, 0 < z.im → x z ≠ 0 → Θ z ≠ 0 →
      (∏ i, (C a * X - C (b i z))) = P.map (eval₂RingHom (RingHom.id ℂ) (1 / x z)) := by
  classical
  choose P hd he using h
  let Q : ℕ → Polynomial ℂ := fun j =>
    ∑ k ∈ Finset.range (d+1), C ((P j).coeff (d-k)) * X^k
  let s : Finset (Option (ZMod 31)) := Finset.univ
  refine ⟨∑ j ∈ Finset.range (s.card+1), C (Q j) * X^j, ?_⟩
  intro z hz hx hΘ
  let F : Polynomial ℂ := ∏ i, (C a * X - C (b i z))
  have hdF : F.natDegree ≤ s.card := by
    refine (natDegree_prod_le s (fun i => C a * X - C (b i z))).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_mul_le.trans (by simp))
        · simp
      _ = s.card := by simp
  have hQ (j : ℕ) : (eval₂RingHom (RingHom.id ℂ) (1 / x z)) (Q j) = F.coeff j := by
    unfold Q
    rw [map_sum]
    simp only [map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.id_apply]
    rw [← sun_reverse_eval (hd j) hx, ← he j z hz hx hΘ]
    rw [← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hx, one_pow, one_mul]
  change F = (Polynomial.mapRingHom (eval₂RingHom (RingHom.id ℂ) (1 / x z))) _
  rw [map_sum]
  symm
  calc
    _ = ∑ j ∈ Finset.range (s.card+1), C (F.coeff j) * X^j := by
      apply Finset.sum_congr rfl
      intro j _
      change Polynomial.map (eval₂RingHom (RingHom.id ℂ) (1 / x z))
        (C (Q j) * X^j) = _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hQ]
    _ = _ := by
      symm
      refine F.as_sum_range_C_mul_X_pow.trans
        (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdF)) ?_)
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j), map_zero, zero_mul]
end Q494.Modular
