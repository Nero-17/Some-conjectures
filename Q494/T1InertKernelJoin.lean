import Q494.T1InertScaled

namespace Q494.Modular
open Polynomial

theorem inert_from_kernel_product {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    {S : Subring ℂ} {K : Type} [Field K] [CharP K p] (φ : ZMod p →+* K)
    (f : S →+* K) (hr : cmRadical ∈ S) (hx : (36 : ℂ)⁻¹ ∈ S)
    (N : ℂ → ℂ) (θ : ℂ) (m : ℕ) (E : Polynomial S) (hE : E.map f = 0) (ht : θ ≠ 0)
    (hv : N (cmRadical/10) = θ ^ (p-1) *
      inertFranelValue (3*(p-1)/4+1) (36 : ℂ)⁻¹)
    (htrans : N (fracAct !![1,-3;0,31] (cmRadical/10) + 1) =
      N (fracAct !![1,-3;0,31] (cmRadical/10)))
    (hinv : slashEven (p-1) N !![1,0;10,1] (fracAct !![1,-3;0,31] (cmRadical/10)) =
      N (fracAct !![1,-3;0,31] (cmRadical/10)))
    (hprod : C ((31 : ℂ)^m) *
      (∏ i : Option (ZMod 31), (X - C (slashEven (p-1) N (hecke 31 i)
        (cmRadical/10) / θ ^ (p-1)))) =
      C ((31 : ℂ)^m) * (X - C (inertFranelValue p (36 : ℂ)⁻¹))^32 +
        E.map S.subtype) :
    InertHeckeInput p := by
  let x : S := ⟨(36 : ℂ)⁻¹,hx⟩
  let P : Polynomial S := C ((31 : S)^m) * (X - C (inertFranelValue p x))^32 + E
  let r : S := ⟨cmRadical,hr⟩
  have hs : r^2 = -30 := by
    apply S.subtype_injective
    rw [map_pow, map_neg, map_ofNat]
    exact cmRadical_sq
  have hk := congrArg f hs
  rw [map_pow, map_neg, map_ofNat] at hk
  have h31 := (inert_norm_factors hp hk (inert_frobenius φ hp hj _ hk)).2.2
  refine inert_from_descended_polynomial hp hj φ S f N θ hr hx P ht hv hinv ?_ _
    (pow_ne_zero m h31) ?_
  · unfold P
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_pow, map_ofNat,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, inertFranelValue_map, show S.subtype x = (36 : ℂ)⁻¹ from rfl,
      ← hprod, eval_mul, eval_prod]
    refine mul_eq_zero_of_right _ ?_
    apply Finset.prod_eq_zero (Finset.mem_univ (some (28 : ZMod 31)))
    rw [eval_sub, eval_X, eval_C, inert_coset_28 _ _ _ htrans, sub_self]
  · unfold P
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_pow, map_ofNat,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, hE, add_zero]

end Q494.Modular
