import Q494.T1InertLevel

namespace Q494.Modular
open Polynomial

theorem inert_from_integral_product {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (Θ t : ℂ → ℂ) (m : ℕ) (E : Polynomial (Polynomial ℤ))
    (ht : Θ (cmRadical/10) ≠ 0) (htcm : t (cmRadical/10) = (36 : ℂ)⁻¹)
    (N : ℂ → ℂ)
    (hN : ∀ z, N z = Θ z ^ (p-1) * inertFranelValue (3*(p-1)/4+1) (t z))
    (hlaw : ∀ M : IntMat, InW10 1 M →
      slashEven (p-1) N M (fracAct !![1,-3;0,31] (cmRadical/10)) =
        N (fracAct !![1,-3;0,31] (cmRadical/10)))
    (hprod : C ((31 : ℂ)^m) *
      (∏ i : Option (ZMod 31), (X - C (slashEven (p-1) N (hecke 31 i)
        (cmRadical/10) / Θ (cmRadical/10) ^ (p-1)))) =
      C ((31 : ℂ)^m) * (X - C (inertFranelValue p (t (cmRadical/10))))^32 +
        C (p : ℂ) * E.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (t (cmRadical/10)))) :
    InertHeckeInput p := by
  have hx : (36 : ℂ)⁻¹ ∈ cmSixRing := by
    have h6 : (6 : ℂ)⁻¹ ∈ cmSixRing := Subring.subset_closure (by simp)
    have h := cmSixRing.pow_mem h6 2
    rw [inv_pow, show (6 : ℂ)^2 = 36 by norm_num] at h
    exact h
  let x : cmSixRing := ⟨(36 : ℂ)⁻¹,hx⟩
  let f := Polynomial.eval₂RingHom (Int.castRingHom cmSixRing) x
  have hf : cmSixRing.subtype.comp f =
      Polynomial.eval₂RingHom (Int.castRingHom ℂ) (36 : ℂ)⁻¹ := by
    apply Polynomial.ringHom_ext
    · intro n
      simp [f]
    · simp [f, x]
  refine inert_from_level_law hp hj N (Θ (cmRadical/10)) m (E.map f) ht ?_ hlaw ?_
  · rw [hN, htcm]
  · rw [htcm] at hprod
    rw [Polynomial.map_map, hf]
    exact hprod

end Q494.Modular
