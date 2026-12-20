import Q494.T1InertKernelJoin

namespace Q494.Modular
open Polynomial

theorem inert_from_common_expansion {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    {S : Subring ℂ} {K : Type} [Field K] [CharP K p] (φ : ZMod p →+* K)
    (f : S →+* K) (hrad : cmRadical ∈ S) (hx : (36 : ℂ)⁻¹ ∈ S)
    (roots : Option (ZMod 31) → PowerSeries S)
    (A : PowerSeries S)
    (hr : ∀ i, PowerSeries.map f (roots i) = PowerSeries.map f A)
    (u : PowerSeries ℤ) (hu : PowerSeries.constantCoeff u = 1)
    (a : ℕ → ℕ → ℂ) (n : ℕ → ℕ)
    (h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^31) = 0)
    (h : ∀ j ∈ Finset.range 32,
      let d : PowerSeries S := 31^(p-1)
      cuspSubst (PowerSeries.X^31) h0 (∑ i ∈ Finset.range (n j),
        PowerSeries.C (a j i) * (PowerSeries.X *
          PowerSeries.map (Int.castRingHom ℂ) u)^i) =
      PowerSeries.map S.subtype (((∏ i, (C d * X - C (roots i))) -
        C (d^32) * (X - C A)^32).coeff j))
    (Θ t N : ℂ → ℂ) (ht : Θ (cmRadical/10) ≠ 0) (htcm : t (cmRadical/10) = (36 : ℂ)⁻¹)
    (hN : ∀ z, N z = Θ z ^ (p-1) * inertFranelValue (3*(p-1)/4+1) (t z))
    (hlaw : ∀ M : IntMat, InW10 1 M →
      let w := fracAct !![1,-3;0,31] (cmRadical/10)
      slashTwo Θ M w = Θ w ∧ t (fracAct M w) = t w)
    (hprod : C ((31 : ℂ)^((p-1)*32)) *
      (∏ i : Option (ZMod 31), (X - C (slashEven (p-1) N (hecke 31 i)
        (cmRadical/10) / Θ (cmRadical/10) ^ (p-1)))) =
      C ((31 : ℂ)^((p-1)*32)) * (X - C (inertFranelValue p (t (cmRadical/10))))^32 +
        ∑ j ∈ Finset.range 32, C (∑ i ∈ Finset.range (n j), a j i * (t (cmRadical/10))^i) * X^j) :
    InertHeckeInput p := by
  let r : S := ⟨cmRadical,hrad⟩
  have hs : r^2 = -30 := by
    apply S.subtype_injective
    rw [map_pow, map_neg, map_ofNat]
    exact cmRadical_sq
  have hk := congrArg f hs
  rw [map_pow, map_neg, map_ofNat] at hk
  have h31 := (inert_norm_factors hp hk (inert_frobenius φ hp hj _ hk)).2.2
  have hd : PowerSeries.map f ((31 : PowerSeries S)^(p-1)) = 1 := by
    rw [map_pow, map_ofNat]
    have he := congrArg (PowerSeries.C : K →+* PowerSeries K)
      (inert_factors31 (p := p) h31).1
    rwa [map_pow, map_ofNat, map_one] at he
  obtain ⟨E,hE,hf⟩ := inert_scaled_cusp f roots A _ hr hd u hu a n h0 h
    (⟨(36 : ℂ)⁻¹,hx⟩ : S)
  have law (M : IntMat) (hM : InW10 1 M) :=
    inert_weight_law (p-1) N Θ t M _ hN (hlaw M hM).1 (hlaw M hM).2
  refine inert_from_kernel_product hp hj φ f hrad hx N (Θ (cmRadical/10))
    ((p-1)*32) E hf ht ?_ ?_ ?_ ?_
  · rw [hN, htcm]
  · have he := law !![1,1;0,1] (by norm_num [InW10, Matrix.det_fin_two])
    have ht' (z : ℂ) : slashEven (p-1) N !![1,1;0,1] z = N (z+1) := by
      simp [slashEven, fracAct, rowValue, Matrix.det_fin_two]
    rw [ht'] at he
    exact he
  · exact law !![1,0;10,1] (by norm_num [InW10, Matrix.det_fin_two])
  · rw [htcm] at hprod
    rw [hE]
    exact hprod

end Q494.Modular
