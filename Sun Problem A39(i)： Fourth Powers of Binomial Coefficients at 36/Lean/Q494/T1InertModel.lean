import Q494.T1InertDifferenceJoin
import Q494.T1InertPolynomial
import Q494.T1InertRootSeries
import Q494.T1CyclotomicReduction

namespace Q494.Modular
open Polynomial

theorem inert_from_hecke_model {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (ζ : cmIntegralSix) (L W u : PowerSeries ℤ) (hu : PowerSeries.constantCoeff u = 1)
    (hL : L = 1 + (p : PowerSeries ℤ)*W)
    (V U : PowerSeries cmIntegralSix)
    (hA : PowerSeries.map (Int.castRingHom cmIntegralSix) L * U^(p-1) =
      inertFranelValue (3*(p-1)/4+1) V)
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
    (hV : F T = PowerSeries.map cmIntegralSix.subtype (inertAt31 V))
    (hR : ∀ i, F (r i) = PowerSeries.map cmIntegralSix.subtype (inertRootSeries p ζ L U i))
    (hR' : ∀ i, G (r i) = (31 : ℂ)^(p-1) *
      (slashEven (p-1) N (hecke 31 i) (cmRadical/10) / Θ (cmRadical/10) ^ (p-1)))
    (P : Polynomial (Polynomial ℂ))
    (h : (∏ i, (C ((31 : D)^(p-1))*X - C (r i))) =
      P.map (Polynomial.eval₂RingHom c T)) :
    InertHeckeInput p := by
  obtain ⟨K,inst,ch,⟨f⟩⟩ := cmCyclotomicReduction p hp
  letI : Field K := inst
  letI : CharP K p := ch
  let φ := ZMod.castHom (dvd_refl p) K
  have hrad : cmRadical ∈ cmIntegralSix := cmSixRing_le_integral cmSixRadical.property
  have hx : (36 : ℂ)⁻¹ ∈ cmIntegralSix := by
    apply cmSixRing_le_integral
    have h6 : (6 : ℂ)⁻¹ ∈ cmSixRing := Subring.subset_closure (by simp)
    have he := cmSixRing.pow_mem h6 2
    rw [inv_pow, show (6 : ℂ)^2 = 36 by norm_num] at he
    exact he
  let b : cmIntegralSix := ⟨cmRadical,hrad⟩
  have hs : b^2 = -30 := by
    apply cmIntegralSix.subtype_injective
    rw [map_pow, map_neg, map_ofNat]
    exact cmRadical_sq
  have hk := congrArg f hs
  rw [map_pow, map_neg, map_ofNat] at hk
  have h31 := (inert_norm_factors hp hk (inert_frobenius φ hp hj _ hk)).2.2
  obtain ⟨a,n,he⟩ := inertDifference_of_product p r T c P h
  refine inert_from_difference hp hj φ f hrad hx (inertRootSeries p ζ L U)
    (inertAt31 (inertFranelValue p V)) (inertRootSeries_map p φ f h31 ζ L W hL V U hA)
    u hu a n (by simp) Θ t N ht htcm hN hlaw c T (inertFranelValue p T) r F G
    hc hc' hT hT' ?_ ?_ hR hR' he
  · rw [inertFranelValue_map, inertFranelValue_map, inertFranelValue_map, hV]
  · rw [inertFranelValue_map, hT']

end Q494.Modular
