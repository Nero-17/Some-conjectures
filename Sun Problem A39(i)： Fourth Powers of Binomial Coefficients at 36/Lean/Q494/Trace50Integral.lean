import Q494.ModularTraceIntegral

namespace Q494.Modular
open PowerSeries

theorem trace50_integral_factor (b : PowerSeries ℤ) (hb : constantCoeff b = 1)
    (a : ℕ → ℂ) (N : ℕ) (d : ℂ) (hd : d ≠ 0) (g : PowerSeries ℤ)
    (h : (∑ i ∈ Finset.range N,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) b)^i) =
      C d * PowerSeries.map (Int.castRingHom ℂ) g) :
    ∃ c : ℕ → ℤ, (∀ n < N, d * (c n : ℂ) = a n) ∧
      (∑ i ∈ Finset.range N, C (c i) * (X*b)^i) = g := by
  have ha := modular_triangular_factor b hb a N d g h
  have hc : ∀ n, ∃ z : ℤ, n < N → d * (z : ℂ) = a n := by
    intro n
    by_cases hn : n < N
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
  have hC : (C d : PowerSeries ℂ) ≠ 0 := by
    intro he
    apply hd
    simpa using congrArg (fun f : PowerSeries ℂ => constantCoeff f) he
  apply mul_left_cancel₀ hC
  rw [← h, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul, map_pow, map_mul, PowerSeries.map_X, PowerSeries.map_C]
  rw [← hc i (Finset.mem_range.mp hi), map_mul, mul_assoc]
  rfl

theorem trace50_integral_p_sq (b : PowerSeries ℤ) (hb : constantCoeff b = 1)
    (a : ℕ → ℂ) (N p : ℕ) (hp : 0 < p) (g : PowerSeries ℤ)
    (h : (∑ i ∈ Finset.range N,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) b)^i) =
      C ((p : ℂ)^2) * PowerSeries.map (Int.castRingHom ℂ) g) :
    ∃ c : ℕ → ℤ, (∀ n < N, (p : ℂ)^2 * (c n : ℂ) = a n) ∧
      (∑ i ∈ Finset.range N, C (c i) * (X*b)^i) = g :=
  trace50_integral_factor b hb a N ((p : ℂ)^2)
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp))) g h

end Q494.Modular
