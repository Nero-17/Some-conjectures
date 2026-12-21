import Q494.ModularPole
import Q494.ModularTriangularJoin

namespace Q494.Modular

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

theorem high_coefficient_descent (f : R →+* S) (P : S[X]) (B T d : R)
    (E : R[X]) (he : P = Polynomial.map f (C B - C T * X + C d * E))
    (k : ℕ) (hk : 2 ≤ k) :
    P.coeff k = f (d * E.coeff k) := by
  have hn : k ≠ 0 := by omega
  have ho : k ≠ 1 := by omega
  rw [he, Polynomial.coeff_map, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul]
  simp [coeff_C, coeff_X, hn, ho, Ne.symm hn, Ne.symm ho]

theorem rotation_high_coefficients {ι : Type*} [Fintype ι] (f : R →+* S)
    (hf : Function.Injective f) (b : ι → S) (P : R[X])
    (h : (∏ i, (1 - C (b i) * X)) = P.map f)
    (q u v w : R) (p : ℕ) (ht : f ((p : R)*q*w) = ∑ i, b i)
    (x : S) (hx : f (q^(p-1)) * x = f (u*v))
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ y : R, f (q^(p-1)) * ((1 - C x * X) *
      ∏ i, (1 - C (f ((p : R)^2*u) * b i) * X)).coeff k = f ((p : R)^2 * y) := by
  obtain ⟨E,e⟩ := clear_rotation_pole f hf b P h q u v w p ht x hx
  have hc := high_coefficient_descent f _ _ _ _ E e k hk
  rw [coeff_C_mul] at hc
  exact ⟨_,hc⟩

end Q494.Modular

namespace Q494.Modular
open PowerSeries

/-- Clearing a Laurent polynomial by t^(p-1) introduces the integral
unit (t/q)^(p-1). The coefficient descent takes place in a common
extension ring, so a root of q may be present in the finite branches. -/
theorem laurent_high_integral {S : Type*} [CommRing S]
    (f : PowerSeries ℂ →+* S) (hf : Function.Injective f)
    (u : PowerSeries ℤ) (hu : constantCoeff u = 1)
    (a : ℕ → ℂ) (N p : ℕ) (y : S)
    (hy : ∃ g : PowerSeries ℤ, y =
      f (PowerSeries.map (Int.castRingHom ℂ) ((p : PowerSeries ℤ)^2 * g)))
    (h : f (∑ i ∈ Finset.range N,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) u) ^ i) =
      f (PowerSeries.map (Int.castRingHom ℂ) u)^(p-1) * y) :
    ∀ n < N, ∃ z : ℤ, (p : ℂ)^2 * (z : ℂ) = a n := by
  obtain ⟨g, rfl⟩ := hy
  apply modular_triangular_p_sq u hu a N p (u^(p-1) * g)
  apply hf
  rw [h]
  simp only [map_mul, map_pow, map_natCast]
  ring

end Q494.Modular
