import Q494.ModularTriangular

namespace Q494

open PowerSeries

/-- After clearing negative powers, any common complex factor of the
integral q-expansion divides each t-coefficient with integral quotient. -/
theorem modular_triangular_factor (u : PowerSeries ℤ) (hu : constantCoeff u = 1)
    (a : ℕ → ℂ) (N : ℕ) (d : ℂ) (g : PowerSeries ℤ)
    (h : (∑ i ∈ Finset.range N,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) u) ^ i) =
      C d * PowerSeries.map (Int.castRingHom ℂ) g) :
    ∀ n < N, ∃ z : ℤ, d * (z : ℂ) = a n := by
  let f : ℤ →+ ℂ :=
    { toFun := fun z => d * (z : ℂ)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  intro n hn
  refine modular_triangular u hu a N f.range ?_ n hn
  intro k _
  rw [h, coeff_C_mul, PowerSeries.coeff_map]
  exact ⟨coeff k g, rfl⟩

theorem modular_triangular_p_sq (u : PowerSeries ℤ) (hu : constantCoeff u = 1)
    (a : ℕ → ℂ) (N p : ℕ) (g : PowerSeries ℤ)
    (h : (∑ i ∈ Finset.range N,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) u) ^ i) =
      C ((p : ℂ) ^ 2) * PowerSeries.map (Int.castRingHom ℂ) g) :
    ∀ n < N, ∃ z : ℤ, (p : ℂ) ^ 2 * (z : ℂ) = a n :=
  modular_triangular_factor u hu a N ((p : ℂ) ^ 2) g h

theorem modular_triangular_integral (u : PowerSeries ℤ) (hu : constantCoeff u = 1)
    (a : ℕ → ℂ) (N : ℕ) (g : PowerSeries ℤ)
    (h : (∑ i ∈ Finset.range N,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) u) ^ i) =
      PowerSeries.map (Int.castRingHom ℂ) g) :
    ∀ n < N, ∃ z : ℤ, (z : ℂ) = a n := by
  simpa only [one_mul] using
    modular_triangular_factor u hu a N 1 g (by simpa only [map_one, one_mul] using h)

end Q494
