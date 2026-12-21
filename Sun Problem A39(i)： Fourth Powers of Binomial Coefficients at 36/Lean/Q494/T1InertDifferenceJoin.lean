import Q494.T1InertCommon
import Q494.T1InertDifference

namespace Q494.Modular
open Polynomial

theorem inert_from_difference {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    {S : Subring ℂ} {K : Type} [Field K] [CharP K p] (φ : ZMod p →+* K)
    (f : S →+* K) (hrad : cmRadical ∈ S) (hx : (36 : ℂ)⁻¹ ∈ S)
    (roots : Option (ZMod 31) → PowerSeries S)
    (A : PowerSeries S)
    (hr : ∀ i, PowerSeries.map f (roots i) = PowerSeries.map f A)
    (u : PowerSeries ℤ) (hu : PowerSeries.constantCoeff u = 1)
    (a : ℕ → ℕ → ℂ) (n : ℕ → ℕ)
    (h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^31) = 0)
    (Θ t N : ℂ → ℂ) (ht : Θ (cmRadical/10) ≠ 0) (htcm : t (cmRadical/10) = (36 : ℂ)⁻¹)
    (hN : ∀ z, N z = Θ z ^ (p-1) * inertFranelValue (3*(p-1)/4+1) (t z))
    (hlaw : ∀ M : IntMat, InW10 1 M →
      let w := fracAct !![1,-3;0,31] (cmRadical/10)
      slashTwo Θ M w = Θ w ∧ t (fracAct M w) = t w)
    {D : Type*} [CommRing D] (c : ℂ →+* D) (T B : D) (r : Option (ZMod 31) → D)
    (F : D →+* PowerSeries ℂ) (G : D →+* ℂ)
    (hc : ∀ z, F (c z) = PowerSeries.C z) (hc' : ∀ z, G (c z) = z)
    (hT : F T = cuspSubst (PowerSeries.X^31) h0
      (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) u))
    (hT' : G T = t (cmRadical/10))
    (hB : F B = PowerSeries.map S.subtype A)
    (hB' : G B = inertFranelValue p (t (cmRadical/10)))
    (hR : ∀ i, F (r i) = PowerSeries.map S.subtype (roots i))
    (hR' : ∀ i, G (r i) = (31 : ℂ)^(p-1) *
      (slashEven (p-1) N (hecke 31 i) (cmRadical/10) / Θ (cmRadical/10) ^ (p-1)))
    (h : inertDifference (31^(p-1)) r B =
      ∑ j ∈ Finset.range 32, C (∑ i ∈ Finset.range (n j), c (a j i)*T^i) * X^j) :
    InertHeckeInput p := by
  refine inert_from_common_expansion hp hj φ f hrad hx roots A hr u hu a n h0 ?_
    Θ t N ht htcm hN hlaw ?_
  · intro j hj'
    have he := inertDifference_specialize F _ r B T c a n h
    simp only [map_pow, map_ofNat, hR, hB, hc, hT] at he
    have hconst (z : ℂ) : cuspSubst (PowerSeries.X^31) h0 (PowerSeries.C z) =
        PowerSeries.C z :=
      (PowerSeries.substAlgHom (R := ℂ) (PowerSeries.HasSubst.of_constantCoeff_zero h0)).commutes z
    change _ = PowerSeries.map S.subtype
      ((inertDifference (31^(p-1)) roots A).coeff j)
    rw [← Polynomial.coeff_map, inertDifference_map, map_pow, map_ofNat, he,
      inert_sum_coeff _ _ _ hj', map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow, hconst]
  · have he := inertDifference_specialize G _ r B T c a n h
    simp only [map_pow, map_ofNat, hR', hB', hc', hT'] at he
    rw [inertDifference_cm, ← pow_mul] at he
    exact (sub_eq_iff_eq_add'.mp he)

end Q494.Modular
