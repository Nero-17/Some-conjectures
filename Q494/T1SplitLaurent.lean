import Q494.T1SplitSpecialize

namespace Q494.Modular
open Polynomial

theorem trace_coeff_specialize {p : ℕ} (hp : p.Prime) (h : 7 < p)
    (b : ℕ → ℤ) (hb : ∀ n < p, (b n : ZMod (p^2)) =
      franelCoeff (p^2) n - (p : ZMod (p^2))*logCoeff (p^2) n) :
    ((∑ n ∈ Finset.range p, b n * 36^(p-1-n) : ℤ) : ZMod (p^2)) =
    (36 : ZMod (p^2))^(p-1) *
      (franelJet (p^2) p 0 franelCoeff - (p : ZMod (p^2))*franelJet (p^2) p 0 logCoeff) := by
  have hv := (reflect_units p hp h).2.1
  simp only [franelJet, pow_zero, one_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have he : (36 : ZMod (p^2))^(p-1) * (36⁻¹ : ZMod (p^2))^n =
      (36 : ZMod (p^2))^(p-1-n) := by
    calc
      _ = (36 : ZMod (p^2))^(p-1-n+n) * (36⁻¹ : ZMod (p^2))^n := by
        rw [Nat.sub_add_cancel (by omega : n ≤ p-1)]
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, hv, one_pow, mul_one]
  rw [hb n hn', ← he]
  ring

theorem split_from_laurent {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (b : ℕ → ℤ) (hb : ∀ n < p, (b n : ZMod (p^2)) =
      franelCoeff (p^2) n - (p : ZMod (p^2))*logCoeff (p^2) n)
    (E : Polynomial cmSixRing)
    (he : (∏ i : Option (ZMod p), (X - C (traceRoot p H (hecke p i) (cmRadical/10)))) =
      X^(p+1) - C ((∑ n ∈ Finset.range p, b n * 36^(p-1-n) : ℤ) : ℂ) * X^p +
        C ((p : ℂ)^2) * E.map cmSixRing.subtype) :
    ∃ t a, SplitHeckeInput p t a := by
  let B : ℤ := ∑ n ∈ Finset.range p, b n * 36^(p-1-n)
  let P : Polynomial cmSixRing :=
    X^(p+1) - C (B : cmSixRing)*X^p + C ((p : cmSixRing)^2)*E
  refine splitHeckeInput_specialize h H hh hs P (B : cmSixRing) ?_ ?_ 0 B ?_ ?_
  · rw [he]
    simp only [P, B, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    simp only [map_intCast, map_pow, map_natCast]
  · exact ⟨E, by unfold P; ring⟩
  · rw [pow_zero,mul_one]
    exact map_intCast cmSixRing.subtype B
  · rw [pow_zero,mul_one]
    exact trace_coeff_specialize Fact.out h b hb

end Q494.Modular
