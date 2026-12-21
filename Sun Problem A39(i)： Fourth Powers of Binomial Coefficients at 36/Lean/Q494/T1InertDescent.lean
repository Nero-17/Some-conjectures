import Q494.T1InertSpecialize

namespace Q494.Modular
open Polynomial

theorem inert_eval_transfer {S : Subring ℂ} {K : Type} [Field K] (f : S →+* K)
    (P : Polynomial S) (x d : S) (z : ℂ) (w : K)
    (hz : z * S.subtype d = S.subtype x) (hw : w * f d = f x)
    (hd : f d ≠ 0) (he : (P.map S.subtype).eval z = 0) :
    (P.map f).eval w = 0 := by
  have aux : ∃ (y : S) (n : ℕ),
      (P.map S.subtype).eval z * (S.subtype d)^n = S.subtype y ∧
      (P.map f).eval w * (f d)^n = f y := by
    clear he
    induction P using Polynomial.induction_on' with
    | add A B hA hB =>
      obtain ⟨a,m,ha,ha'⟩ := hA
      obtain ⟨b,n,hb,hb'⟩ := hB
      refine ⟨a*d^n + b*d^m,m+n,?_,?_⟩
      · rw [Polynomial.map_add, eval_add, map_add, map_mul, map_mul, map_pow, map_pow,
          ← ha, ← hb, pow_add]
        ring
      · rw [Polynomial.map_add, eval_add, map_add, map_mul, map_mul, map_pow, map_pow,
          ← ha', ← hb', pow_add]
        ring
    | monomial n a =>
      refine ⟨a*x^n,n,?_,?_⟩
      · rw [Polynomial.map_monomial, eval_monomial, mul_assoc, ← mul_pow, hz, map_mul, map_pow]
      · rw [Polynomial.map_monomial, eval_monomial, mul_assoc, ← mul_pow, hw, map_mul, map_pow]
  obtain ⟨y,n,hy,hy'⟩ := aux
  rw [he, zero_mul] at hy
  have h0 : y = 0 := S.subtype_injective (hy.symm.trans (map_zero _).symm)
  rw [h0, map_zero] at hy'
  exact (mul_eq_zero.mp hy').resolve_right (pow_ne_zero _ hd)

theorem inert_from_descended_polynomial {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    {K : Type} [Field K] [CharP K p] (φ : ZMod p →+* K)
    (S : Subring ℂ) (f : S →+* K) (N : ℂ → ℂ) (θ : ℂ)
    (hr : cmRadical ∈ S) (hx : (36 : ℂ)⁻¹ ∈ S)
    (P : Polynomial S) (ht : θ ≠ 0)
    (hv : N (cmRadical/10) = θ ^ (p-1) *
      inertFranelValue (3*(p-1)/4+1) (36 : ℂ)⁻¹)
    (hinv : slashEven (p-1) N !![1,0;10,1] (fracAct !![1,-3;0,31] (cmRadical/10)) =
      N (fracAct !![1,-3;0,31] (cmRadical/10)))
    (hroot : (P.map S.subtype).eval
      (slashEven (p-1) N !![1,-3;0,31] (cmRadical/10) / θ ^ (p-1)) = 0)
    (c : K) (hc : c ≠ 0)
    (hpoly : P.map f = C c *
      (X - C (f (inertFranelValue p (⟨(36 : ℂ)⁻¹, hx⟩ : S))))^32) :
    InertHeckeInput p := by
  let x : S := ⟨(36 : ℂ)⁻¹,hx⟩
  let r : S := ⟨cmRadical,hr⟩
  let a := inertFranelValue (3*(p-1)/4+1) x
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
  have hs : r^2 = -30 := by
    apply S.subtype_injective
    rw [map_pow, map_neg, map_ofNat]
    exact cmRadical_sq
  have hk := congrArg f hs
  rw [map_pow, map_neg, map_ofNat] at hk
  have hn := (inert_norm_factors hp hk (inert_frobenius φ hp hj _ hk)).1
  have hz : (cmRadical/10)^2 = -3 / 10 := by rw [div_pow, cmRadical_sq]; norm_num
  have hd : 1 + cmRadical ≠ 0 := by
    intro h
    have h' : cmRadical = -1 := by linear_combination h
    have e := cmRadical_sq
    rw [h'] at e
    norm_num at e
  have ha : N (cmRadical/10) = θ^(p-1) * S.subtype a := by
    rw [hv]
    exact congrArg (fun t : ℂ => θ ^ (p-1) * t)
      (inertFranelValue_map S.subtype (3*(p-1)/4+1) x).symm
  let w := (31 : K)^(p-1) / (1+f r)^(2*(p-1)) * f a
  have hw : (P.map f).eval w = 0 := by
    refine inert_eval_transfer f P (31^(p-1)*a) ((1+r)^(2*(p-1))) _ w ?_ ?_ ?_ hroot
    · rw [inert_fixed_factor _ N _ θ _ hz ht ha hinv]
      simp only [map_pow, map_add, map_one, map_mul, map_ofNat]
      have er : S.subtype r = cmRadical := rfl
      rw [er, show 10 * (cmRadical/10) = cmRadical by ring, mul_right_comm,
        div_mul_cancel₀ _ (pow_ne_zero _ hd)]
    · simp only [w, map_pow, map_add, map_one, map_mul, map_ofNat]
      rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    · simp only [map_pow, map_add, map_one]
      exact pow_ne_zero _ hn
  rw [hpoly, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C] at hw
  have hpow := (mul_eq_zero.mp hw).resolve_left hc
  have hw' : w = f (inertFranelValue p x) := by
    apply sub_eq_zero.mp
    by_contra hne
    exact pow_ne_zero 32 hne hpow
  refine ⟨K, inferInstance, inferInstance, φ, f r, fun _ => w, 0, hk, ?_, ?_⟩
  · change w = _
    rw [← hval]
  · change (∏ _j : Fin 32, (X - C w)) = _
    rw [hw', hval]
    simp

end Q494.Modular

