import Q494.T1SplitLaurent

namespace Q494.Modular
open Polynomial

theorem cm_laurent_value (p N : ℕ) (a : ℕ → ℂ)
    (ha : ∀ n < N, ∃ z : ℤ, (p : ℂ)^2 * (z : ℂ) = a n) :
    ∃ z : cmSixRing, (36 : ℂ)^(p-1) *
      (∑ n ∈ Finset.range N, a n * ((36 : ℂ)⁻¹)^n) =
        (p : ℂ)^2 * cmSixRing.subtype z := by
  let v : cmSixRing := ⟨(6 : ℂ)⁻¹, Subring.subset_closure (by simp)⟩
  have hv : cmSixRing.subtype (v^2) = (36 : ℂ)⁻¹ := by
    rw [map_pow]
    change ((6 : ℂ)⁻¹)^2 = _
    rw [inv_pow]
    norm_num
  have he : ∀ n, ∃ z : ℤ, n < N → (p : ℂ)^2 * (z : ℂ) = a n := by
    intro n
    by_cases hn : n < N
    · obtain ⟨z,hz⟩ := ha n hn
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose z hz using he
  refine ⟨36^(p-1) * ∑ n ∈ Finset.range N, (z n : cmSixRing) * (v^2)^n, ?_⟩
  rw [map_mul, map_pow, map_ofNat, map_sum, mul_left_comm ((p : ℂ)^2)]
  conv_rhs => rhs; rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [map_mul, map_intCast, map_pow, hv, ← mul_assoc, hz n (Finset.mem_range.mp hn)]

theorem cm_laurent_remainder (p : ℕ) (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (s : Finset ℕ)
    (ha : ∀ i ∈ s, ∀ n < N i, ∃ z : ℤ, (p : ℂ)^2 * (z : ℂ) = a i n) :
    ∃ E : Polynomial cmSixRing,
      (∑ i ∈ s, C ((36 : ℂ)^(p-1) *
        (∑ n ∈ Finset.range (N i), a i n * ((36 : ℂ)⁻¹)^n)) * X^i) =
        C ((p : ℂ)^2) * E.map cmSixRing.subtype := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨E,hE⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    obtain ⟨z,hz⟩ := cm_laurent_value p (N i) (a i) (ha i (Finset.mem_insert_self _ _))
    refine ⟨C z * X^i + E, ?_⟩
    rw [Finset.sum_insert hi, hE, hz, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, mul_add, mul_assoc]

theorem split_from_integral_coefficients {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (b : ℕ → ℤ) (hb : ∀ n < p, (b n : ZMod (p^2)) =
      franelCoeff (p^2) n - (p : ZMod (p^2))*logCoeff (p^2) n)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (ha : ∀ i < p, ∀ n < N i, ∃ z : ℤ, (p : ℂ)^2 * (z : ℂ) = a i n)
    (he : (∏ i : Option (ZMod p), (X - C (traceRoot p H (hecke p i) (cmRadical/10)))) =
      X^(p+1) - C ((∑ n ∈ Finset.range p, b n * 36^(p-1-n) : ℤ) : ℂ) * X^p +
      ∑ i ∈ Finset.range p, C ((36 : ℂ)^(p-1) *
        (∑ n ∈ Finset.range (N i), a i n * ((36 : ℂ)⁻¹)^n)) * X^i) :
    ∃ t a, SplitHeckeInput p t a := by
  obtain ⟨E,hE⟩ := cm_laurent_remainder p N a (Finset.range p)
    (fun i hi => ha i (Finset.mem_range.mp hi))
  rw [hE] at he
  exact split_from_laurent h H hh hs b hb E he

end Q494.Modular
