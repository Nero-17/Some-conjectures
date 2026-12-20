import Q494.T1InertIntegral
import Q494.ModularTriangularJoin

namespace Q494.Modular
open Polynomial

theorem inert_coefficient_lift (p n : ℕ) (a : ℕ → ℂ)
    (u : PowerSeries ℤ) (hu : PowerSeries.constantCoeff u = 1)
    (g : PowerSeries ℤ)
    (hg : (∑ i ∈ Finset.range n,
      PowerSeries.C (a i) * (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) u)^i) =
      PowerSeries.C (p : ℂ) * PowerSeries.map (Int.castRingHom ℂ) g) :
    ∃ e : Polynomial ℤ, ∀ x : ℂ,
      (∑ i ∈ Finset.range n, a i * x^i) =
        (p : ℂ) * Polynomial.eval₂RingHom (Int.castRingHom ℂ) x e := by
  have hc := modular_triangular_factor u hu a n p g hg
  have hw : ∀ i, ∃ z : ℤ, i < n → (p : ℂ) * (z : ℂ) = a i := by
    intro i
    by_cases hi : i < n
    · obtain ⟨z,hz⟩ := hc i hi
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose b hb using hw
  refine ⟨∑ i ∈ Finset.range n, C (b i) * X^i, ?_⟩
  intro x
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hb i (Finset.mem_range.mp hi), mul_assoc, map_mul, map_pow]
  simp

theorem inert_polynomial_lift (p : ℕ) (s : Finset ℕ) (n : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (u : PowerSeries ℤ) (hu : PowerSeries.constantCoeff u = 1)
    (g : ℕ → PowerSeries ℤ)
    (hg : ∀ j ∈ s, (∑ i ∈ Finset.range (n j),
      PowerSeries.C (a j i) * (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) u)^i) =
      PowerSeries.C (p : ℂ) * PowerSeries.map (Int.castRingHom ℂ) (g j)) :
    ∃ E : Polynomial (Polynomial ℤ), ∀ x : ℂ,
      (∑ j ∈ s, C (∑ i ∈ Finset.range (n j), a j i * x^i) * X^j) =
        C (p : ℂ) * E.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => by simp⟩
  | @insert j s hj ih =>
    obtain ⟨E,hE⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    obtain ⟨e,he⟩ := inert_coefficient_lift p (n j) (a j) u hu (g j)
      (hg j (Finset.mem_insert_self _ _))
    refine ⟨C e * X^j + E, ?_⟩
    intro x
    rw [Finset.sum_insert hj, hE x, he x, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, mul_add, mul_assoc]

theorem inert_weight_law (k : ℕ) (N Θ t : ℂ → ℂ) (M : IntMat) (z : ℂ)
    (hN : ∀ w, N w = Θ w ^ k * inertFranelValue (3*k/4+1) (t w))
    (hΘ : slashTwo Θ M z = Θ z) (ht : t (fracAct M z) = t z) :
    slashEven k N M z = N z := by
  rw [slashEven, hN, hN z, ht, ← hΘ, slashTwo, mul_pow, div_pow, ← pow_mul, mul_assoc]

theorem inert_from_cusp {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (Θ t : ℂ → ℂ) (m : ℕ) (n : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (u : PowerSeries ℤ) (hu : PowerSeries.constantCoeff u = 1)
    (g : ℕ → PowerSeries ℤ)
    (hg : ∀ j ∈ Finset.range 32, (∑ i ∈ Finset.range (n j),
      PowerSeries.C (a j i) * (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) u)^i) =
      PowerSeries.C (p : ℂ) * PowerSeries.map (Int.castRingHom ℂ) (g j))
    (ht : Θ (cmRadical/10) ≠ 0) (htcm : t (cmRadical/10) = (36 : ℂ)⁻¹)
    (N : ℂ → ℂ)
    (hN : ∀ z, N z = Θ z ^ (p-1) * inertFranelValue (3*(p-1)/4+1) (t z))
    (hlaw : ∀ M : IntMat, InW10 1 M →
      let w := fracAct !![1,-3;0,31] (cmRadical/10)
      slashTwo Θ M w = Θ w ∧ t (fracAct M w) = t w)
    (hprod : C ((31 : ℂ)^m) *
      (∏ i : Option (ZMod 31), (X - C (slashEven (p-1) N (hecke 31 i)
        (cmRadical/10) / Θ (cmRadical/10) ^ (p-1)))) =
      C ((31 : ℂ)^m) * (X - C (inertFranelValue p (t (cmRadical/10))))^32 +
        ∑ j ∈ Finset.range 32, C (∑ i ∈ Finset.range (n j), a j i * (t (cmRadical/10))^i) * X^j) :
    InertHeckeInput p := by
  obtain ⟨E,hE⟩ := inert_polynomial_lift p (Finset.range 32) n a u hu g hg
  rw [hE] at hprod
  refine inert_from_integral_product hp hj Θ t m E ht htcm N hN ?_ hprod
  intro M hM
  exact inert_weight_law _ N Θ t M _ hN (hlaw M hM).1 (hlaw M hM).2

end Q494.Modular

