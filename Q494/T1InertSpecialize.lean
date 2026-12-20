import Q494.T1InertCMJoin
import Q494.T1CMArithmetic
import Q494.ReflectUnits

namespace Q494.Modular

open Polynomial

noncomputable def inertFranelValue {R : Type} [CommRing R] (m : ℕ) (x : R) : R :=
  ∑ n ∈ Finset.range m, (∑ j ∈ Finset.range (n+1), (n.choose j : R)^4) * x^n

theorem inertFranelValue_map {R K : Type} [CommRing R] [CommRing K]
    (f : R →+* K) (m : ℕ) (x : R) :
    f (inertFranelValue m x) = inertFranelValue m (f x) := by
  simp only [inertFranelValue, map_sum, map_mul, map_pow, map_natCast]

theorem inertHeckeInput_specialize {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    {K : Type} [Field K] [CharP K p] (φ : ZMod p →+* K)
    (S : Subring ℂ) (f : S →+* K) (N : ℂ → ℂ) (θ : ℂ)
    (hr : cmRadical ∈ S) (hx : (36 : ℂ)⁻¹ ∈ S)
    (roots : Option (ZMod 31) → S) (ht : θ ≠ 0)
    (hv : N (cmRadical/10) = θ ^ (p-1) *
      inertFranelValue (3*(p-1)/4+1) (36 : ℂ)⁻¹)
    (hinv : slashEven (p-1) N !![1,0;10,1] (fracAct !![1,-3;0,31] (cmRadical/10)) =
      N (fracAct !![1,-3;0,31] (cmRadical/10)))
    (hroot : (roots (some 28) : ℂ) =
      slashEven (p-1) N !![1,-3;0,31] (cmRadical/10) / θ ^ (p-1))
    (hpoly : Polynomial.map f (∏ j, (X - C (roots j))) =
      (X - C (f (inertFranelValue p (⟨(36 : ℂ)⁻¹, hx⟩ : S))))^32) :
    InertHeckeInput p := by
  let x : S := ⟨(36 : ℂ)⁻¹, hx⟩
  have hS : (36 : S) * x = 1 := by
    apply S.subtype_injective
    rw [map_mul, map_ofNat, map_one]
    change (36 : ℂ) * 36⁻¹ = 1
    norm_num
  have h1 := congrArg f hS
  rw [map_mul, map_ofNat, map_one] at h1
  have h2 := congrArg (φ.comp (doubleRed p)) (reflect_units p Fact.out hp).2.1
  rw [map_mul, map_ofNat, map_one] at h2
  have he : f x = φ (doubleRed p ((36 : ZMod (p^2))⁻¹)) :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
  have hval (m : ℕ) : f (inertFranelValue m x) =
      ∑ n ∈ Finset.range m, φ (franelCoeff p n) *
        (φ (doubleRed p ((36 : ZMod (p^2))⁻¹)))^n := by
    rw [inertFranelValue_map, he]
    simp only [inertFranelValue, franelCoeff, map_sum, map_pow, map_natCast]
  refine inertHeckeInput_of_cm hp hj φ S f N (cmRadical/10) θ ⟨cmRadical,hr⟩
    (inertFranelValue (3*(p-1)/4+1) x) roots ?_ ?_ ht ?_ hinv hroot (hval _) ?_
  · rw [div_pow, cmRadical_sq]
    norm_num
  · change cmRadical = 10 * (cmRadical/10)
    ring
  · rw [hv]
    exact congrArg (fun t : ℂ => θ ^ (p-1) * t)
      (inertFranelValue_map S.subtype (3*(p-1)/4+1) x).symm
  · rw [← hval p]
    exact hpoly

end Q494.Modular
