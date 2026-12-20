import Q494.ModularProductMap
import Q494.ModularCMComplex
import Q494.DigitTraceSplit

namespace Q494.Modular
open Polynomial

variable {D S : Type*} [CommRing D] [CommRing S]

theorem hecke_cusp_low {p : ℕ} [Fact p.Prime] {ζ : ℂ}
    (r u v t : PowerSeries ℤ) (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    (h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^p) = 0)
    (c : ℂ →+* D) (T : D) (roots : Option (ZMod p) → D)
    (F : D →+* S) (G : PowerSeries ℂ →+* S) (hg : Function.Injective G)
    (hc : ∀ x, F (c x) = G (PowerSeries.C x))
    (hT : F T = G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)))
    (hinf : G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X^(p-1))) *
      F (roots none) = G (traceAtPowerHom (Fact.out : p.Prime).pos (u*v)))
    (hfin : ∀ i, F (roots (some i)) =
      G (traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val))
    (hlow : ∀ j < p, T^(p-1) * (∏ i, (X - C (roots i))).coeff j =
      ∑ i ∈ Finset.range (N j), c (a j i) * T^i) :
    ∀ j < p, let f := traceAtPowerHom (Fact.out : p.Prime).pos
            cuspSubst (PowerSeries.X^p) h0 (∑ i ∈ Finset.range (N j),
              PowerSeries.C (a j i) * (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) t)^i) =
              (f t)^(p-1) * ((C (f (PowerSeries.X^(p-1))) -
                C (f (u*v)) * X) *
                (∏ i ∈ Finset.range p, (1 - C (f ((p : PowerSeries ℤ)^2*u) *
                  regularRotation p ζ r i) * X))).coeff (p+1-j) := by
  intro j hj
  let f := traceAtPowerHom (Fact.out : p.Prime).pos
  have he := cleared_coeff_map F G roots (f (PowerSeries.X^(p-1))) (f (u*v))
    (fun i => f ((p : PowerSeries ℤ)^2*u) * regularRotation p ζ r i) hinf hfin j hj
  have hs := congrArg F (hlow j hj)
  rw [map_mul, map_pow, map_sum] at hs
  have hconst (x : ℂ) : cuspSubst (PowerSeries.X^p) h0 (PowerSeries.C x) = PowerSeries.C x := by
    exact (PowerSeries.substAlgHom (R := ℂ) (PowerSeries.HasSubst.of_constantCoeff_zero h0)).commutes x
  have heq : cuspSubst (PowerSeries.X^p) h0
      (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) t) = f (PowerSeries.X*t) := by
    rw [show f (PowerSeries.X*t) = cuspSubst (PowerSeries.X^p) h0
      (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*t)) by rfl, map_mul (PowerSeries.map _),
      PowerSeries.map_X]
  apply hg
  rw [map_mul, ← he, map_pow]
  rw [map_sum, map_sum]
  calc
    _ = ∑ i ∈ Finset.range (N j), F (c (a j i) * T^i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, hconst, map_pow, heq, map_mul G, map_pow G, map_mul F, hc, map_pow F, hT]
    _ = _ := by
      rw [← hs, hT, map_mul f, map_mul G, mul_pow, map_pow f, map_pow G]
      ring

end Q494.Modular

