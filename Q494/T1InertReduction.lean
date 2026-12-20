import Q494.T1InertDescent
import Q494.T1CMReduction

namespace Q494.Modular
open Polynomial

theorem inert_from_remainder {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (N : ℂ → ℂ) (θ : ℂ) (m : ℕ) (E : Polynomial cmSixRing) (ht : θ ≠ 0)
    (hv : N (cmRadical/10) = θ ^ (p-1) *
      inertFranelValue (3*(p-1)/4+1) (36 : ℂ)⁻¹)
    (hinv : slashEven (p-1) N !![1,0;10,1] (fracAct !![1,-3;0,31] (cmRadical/10)) =
      N (fracAct !![1,-3;0,31] (cmRadical/10)))
    (hroot : (C ((31 : ℂ)^m) * (X - C (inertFranelValue p (36 : ℂ)⁻¹))^32 +
        C (p : ℂ) * E.map cmSixRing.subtype).eval
      (slashEven (p-1) N !![1,-3;0,31] (cmRadical/10) / θ ^ (p-1)) = 0) :
    InertHeckeInput p := by
  let K := AlgebraicClosure (ZMod p)
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-30 : K) (by decide : 0 < 2)
  have hu : IsUnit (6 : K) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have h6 : ((6 : ℕ) : K) = 0 := by simpa using h
    have hd := (CharP.cast_eq_zero_iff K p 6).mp h6
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    omega
  obtain ⟨f,_⟩ := cmReductionAux r hr hu
  have hx : (36 : ℂ)⁻¹ ∈ cmSixRing := by
    have h6 : (6 : ℂ)⁻¹ ∈ cmSixRing := Subring.subset_closure (by simp)
    have h := cmSixRing.pow_mem h6 2
    rw [inv_pow, show (6 : ℂ)^2 = 36 by norm_num] at h
    exact h
  let x : cmSixRing := ⟨(36 : ℂ)⁻¹,hx⟩
  let P : Polynomial cmSixRing := C ((31 : cmSixRing)^m) * (X - C (inertFranelValue p x))^32 + C (p : cmSixRing) * E
  have h31 := (inert_norm_factors hp hr (inert_frobenius φ hp hj r hr)).2.2
  refine inert_from_descended_polynomial hp hj φ cmSixRing f N θ
    cmSixRadical.property hx P ht hv hinv ?_ _ (pow_ne_zero m h31) ?_
  · unfold P
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_pow, map_ofNat,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C, map_natCast, inertFranelValue_map]
    exact hroot
  · unfold P
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_pow, map_ofNat,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C, map_natCast,
      CharP.cast_eq_zero K p, map_zero, zero_mul, add_zero]

end Q494.Modular

