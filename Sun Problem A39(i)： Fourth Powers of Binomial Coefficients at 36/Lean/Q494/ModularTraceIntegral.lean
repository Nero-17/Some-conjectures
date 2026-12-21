import Q494.ModularTriangularJoin

namespace Q494.Modular
open PowerSeries

/-- Transfer the cleared trace q-series to its unique polynomial of
degree at most p-1. The quotient H(q)/q is u and q^p/H(q^p) is v. -/
theorem trace_integral_prefix (p : ℕ) (a : ℕ → ℂ)
    (b u v w : PowerSeries ℤ) (hb : constantCoeff b = 1)
    (h : (∑ i ∈ Finset.range p,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) b)^i) =
      PowerSeries.map (Int.castRingHom ℂ)
        (b^(p-1) * (u*v + (p : PowerSeries ℤ)^3 * X^p * u * w))) :
    ∃ c : ℕ → ℤ, (∀ n < p, (c n : ℂ) = a n) ∧
      (∑ i ∈ Finset.range p, C (c i) * (X*b)^i) =
        b^(p-1) * (u*v + (p : PowerSeries ℤ)^3 * X^p * u * w) := by
  have ha := modular_triangular_integral b hb a p _ h
  have hc : ∀ n, ∃ z : ℤ, n < p → (z : ℂ) = a n := by
    intro n
    by_cases hn : n < p
    · obtain ⟨z,hz⟩ := ha n hn
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun he => (hn he).elim⟩
  choose c hc using hc
  refine ⟨c,hc,?_⟩
  have e : Function.Injective (PowerSeries.map (Int.castRingHom ℂ)) := by
    intro A B eAB
    ext n
    have he := congrArg (coeff n) eAB
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at he
    exact Int.cast_injective (α := ℂ) he
  apply e
  rw [← h, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul, map_pow, map_mul, PowerSeries.map_X, PowerSeries.map_C]
  rw [← hc i (Finset.mem_range.mp hi)]
  rfl

end Q494.Modular

