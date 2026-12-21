import Q494.ModularCuspUnit
import Q494.ModularTraceIntegral

namespace Q494.Modular
open PowerSeries

theorem subst_power_coeff {p : ℕ} (hp : 0 < p) (h : constantCoeff ((X : PowerSeries ℂ)^p) = 0)
    (n : ℕ) (A : PowerSeries ℂ) :
    coeff (p*n) (cuspSubst (X^p) h A) = coeff n A := by
  rw [cuspSubst_apply, coeff_subst' (HasSubst.of_constantCoeff_zero h)]
  simp only [smul_eq_mul, ← pow_mul]
  trans ∑ i ∈ ({n} : Finset ℕ), coeff i A * coeff (p*n) (X^(p*i) : PowerSeries ℂ)
  · apply finsum_eq_sum_of_support_subset
    intro i hi
    change i ∈ ({n} : Finset ℕ)
    rw [Finset.mem_singleton]
    by_contra hne
    have he : p * i ≠ p * n := fun e => hne (Nat.eq_of_mul_eq_mul_left hp e)
    change coeff i A * coeff (p*n) (X^(p*i) : PowerSeries ℂ) ≠ 0 at hi
    exact hi (by simp [coeff_X_pow, he, Ne.symm he])
  · simp [coeff_X_pow]

theorem subst_power_injective {p : ℕ} (hp : 0 < p)
    (h : constantCoeff ((X : PowerSeries ℂ)^p) = 0) :
    Function.Injective (cuspSubst (X^p) h) := by
  intro A B e
  ext n
  exact (subst_power_coeff hp h n A).symm.trans
    ((congrArg (coeff (p*n)) e).trans (subst_power_coeff hp h n B))

theorem cusp_to_laurent {p : ℕ} {ζ : ℂ} (hp : 1 < p)
    (hz : IsPrimitiveRoot ζ p) (a u v b : PowerSeries ℤ) (hb : constantCoeff b = 1)
    (P : Polynomial (PowerSeries ℤ))
    (h : (∏ i ∈ Finset.range p, (1 - Polynomial.C (regularRotation p ζ a i) * Polynomial.X)) =
      P.map (traceAtPowerHom (Nat.zero_lt_of_lt hp)))
    (k : ℕ) (hk : 2 ≤ k) (N : ℕ) (c : ℕ → ℂ)
    (h0 : constantCoeff ((X : PowerSeries ℂ)^p) = 0)
    (hexp : let f := traceAtPowerHom (Nat.zero_lt_of_lt hp)
            cuspSubst (X^p) h0 (∑ i ∈ Finset.range N,
              C (c i) * (X * PowerSeries.map (Int.castRingHom ℂ) b)^i) =
              (f b)^(p-1) * ((Polynomial.C (f (X^(p-1))) -
                Polynomial.C (f (u*v)) * Polynomial.X) *
                (∏ i ∈ Finset.range p, (1 - Polynomial.C (f ((p : PowerSeries ℤ)^2*u) *
                  regularRotation p ζ a i) * Polynomial.X))).coeff k) :
    ∀ n < N, ∃ z : ℤ, (p : ℂ)^2 * (z : ℂ) = c n := by
  have hy := cusp_product_integral hp hz a u v P h k hk
  exact laurent_high_integral (cuspSubst (X^p) h0)
    (subst_power_injective (Nat.zero_lt_of_lt hp) h0) b hb c N p _ hy hexp

end Q494.Modular
