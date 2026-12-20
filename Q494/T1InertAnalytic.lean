import Q494.T1InertCast
import Q494.T1CyclotomicFacts
import Q494.T1InertModel

namespace Q494.Modular
open PowerSeries

theorem inert_root_of_cleared (p : ℕ) (ζ : ℂ) (L B U : PowerSeries ℤ)
    (hu : B * U = 1) (i : Option (ZMod 31)) (z : PowerSeries ℂ)
    (h : z * (inertAt31 (PowerSeries.map (Int.castRingHom ℂ) B))^(p-1) =
      (if i = none then (31 : PowerSeries ℂ)^(2*(p-1)) else 1) *
        inertBranch31 ζ i (PowerSeries.map (Int.castRingHom ℂ) L)) :
    z = inertRootSeries p ζ L (PowerSeries.map (Int.castRingHom ℂ) U) i := by
  unfold inertRootSeries
  rw [← h, mul_assoc, ← mul_pow, ← map_mul, ← map_mul, hu, map_one, map_one, one_pow, mul_one]

open Polynomial in
theorem inert_from_analytic_roots {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (ζ : ℂ) (hζ : ζ ^ 31 = 1) (B W u : PowerSeries ℤ)
    (hu : constantCoeff u = 1) (hb : constantCoeff B = 1)
    (hL : B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u) =
      1 + (p : PowerSeries ℤ)*W)
    (Θ t N : ℂ → ℂ) (ht : Θ (cmRadical/10) ≠ 0) (htcm : t (cmRadical/10) = (36 : ℂ)⁻¹)
    (hN : ∀ z, N z = Θ z ^ (p-1) * inertFranelValue (3*(p-1)/4+1) (t z))
    (hlaw : ∀ M : IntMat, InW10 1 M →
      let w := fracAct !![1,-3;0,31] (cmRadical/10)
      slashTwo Θ M w = Θ w ∧ t (fracAct M w) = t w)
    {D : Type} [CommRing D] (c : ℂ →+* D) (T : D) (r : Option (ZMod 31) → D)
    (F : D →+* PowerSeries ℂ) (G : D →+* ℂ)
    (hc : ∀ z, F (c z) = PowerSeries.C z) (hc' : ∀ z, G (c z) = z)
    (hT : F T = inertAt31 (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) u))
    (hT' : G T = t (cmRadical/10))
    (hR : ∀ i, F (r i) * (inertAt31 (PowerSeries.map (Int.castRingHom ℂ) B))^(p-1) =
      (if i = none then (31 : PowerSeries ℂ)^(2*(p-1)) else 1) *
        inertBranch31 ζ i (PowerSeries.map (Int.castRingHom ℂ)
          (B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u))))
    (hR' : ∀ i, G (r i) = (31 : ℂ)^(p-1) *
      (slashEven (p-1) N (hecke 31 i) (cmRadical/10) / Θ (cmRadical/10) ^ (p-1)))
    (P : Polynomial (Polynomial ℂ))
    (h : (∏ i, (Polynomial.C ((31 : D)^(p-1))*Polynomial.X - Polynomial.C (r i))) =
      P.map (Polynomial.eval₂RingHom c T)) :
    InertHeckeInput p := by
  obtain ⟨v,hv⟩ := inverse_cusp_unit B hb
  let U := 1 + PowerSeries.X * v
  let L := B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u)
  let ζ' : cmIntegralSix := ⟨ζ,cmIntegralSix_root31 hζ⟩
  let e := PowerSeries.map (Int.castRingHom cmIntegralSix)
  refine inert_from_hecke_model hp hj ζ' L W u hu hL (e (PowerSeries.X*u)) (e U)
    (inert_cusp_N_cast p B _ U hv) Θ t N ht htcm hN hlaw c T r F G hc hc' hT hT'
    ?_ ?_ hR' P h
  · unfold e
    rw [inert_map_at31, inert_map_int, map_mul, PowerSeries.map_X, hT]
  · intro i
    unfold e
    rw [inert_map_root, inert_map_int]
    exact inert_root_of_cleared p ζ L B U hv i (F (r i)) (hR i)

end Q494.Modular
