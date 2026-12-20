import Q494.InertJoin
import Q494.ModularSlash

namespace Q494.Modular

open Polynomial

theorem inertHeckeInput_of_cm {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    {K : Type} [Field K] [CharP K p] (φ : ZMod p →+* K)
    (S : Subring ℂ) (f : S →+* K) (N : ℂ → ℂ) (z θ : ℂ)
    (r a : S) (roots : Option (ZMod 31) → S)
    (hz : z ^ 2 = -3 / 10) (hr : (r : ℂ) = 10 * z) (ht : θ ≠ 0)
    (hv : N z = θ ^ (p-1) * (a : ℂ))
    (hinv : slashEven (p-1) N !![1,0;10,1] (fracAct !![1,-3;0,31] z) =
      N (fracAct !![1,-3;0,31] z))
    (hroot : (roots (some 28) : ℂ) = slashEven (p-1) N !![1,-3;0,31] z / θ ^ (p-1))
    (ha : f a = ∑ n ∈ Finset.range (3*(p-1)/4+1), φ (franelCoeff p n) *
      (φ (doubleRed p ((36 : ZMod (p^2))⁻¹)))^n)
    (hpoly : Polynomial.map f (∏ j, (X - C (roots j))) =
      (X - C (∑ n ∈ Finset.range p, φ (franelCoeff p n) *
        (φ (doubleRed p ((36 : ZMod (p^2))⁻¹)))^n))^32) :
    InertHeckeInput p := by
  have hs : r ^ 2 = -30 := by
    apply S.subtype_injective
    rw [map_pow, map_neg, map_ofNat]
    change (r : ℂ)^2 = -30
    rw [hr]
    linear_combination 100 * hz
  have hk := congrArg f hs
  rw [map_pow, map_neg, map_ofNat] at hk
  have hn := (inert_norm_factors hp hk (inert_frobenius φ hp hj _ hk)).1
  have hd : 1 + 10 * z ≠ 0 := by
    intro h
    have he : z = -1 / 10 := by linear_combination h / 10
    rw [he] at hz
    norm_num at hz
  have he : roots (some 28) * (1+r)^(2*(p-1)) = 31^(p-1) * a := by
    apply S.subtype_injective
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat]
    change (roots (some 28) : ℂ) * (1+(r : ℂ))^(2*(p-1)) = 31^(p-1) * (a : ℂ)
    rw [hr, hroot, inert_fixed_factor _ N z θ _ hz ht hv hinv,
      mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  have hm := congrArg f he
  simp only [map_mul, map_pow, map_add, map_one, map_ofNat] at hm
  let e : Fin 32 ≃ Option (ZMod 31) := Fintype.equivOfCardEq (by
    simp [Fintype.card_option, ZMod.card])
  refine ⟨K, inferInstance, inferInstance, φ, f r, fun j => f (roots (e j)),
    e.symm (some 28), hk, ?_, ?_⟩
  · change f (roots (e (e.symm (some 28)))) = _
    rw [e.apply_symm_apply, ← ha, div_mul_eq_mul_div]
    exact (eq_div_iff (pow_ne_zero _ hn)).mpr hm
  · change (∏ j, (X - C (f (roots (e j))))) = _
    rw [Equiv.prod_comp e (fun j => X - C (f (roots j)))]
    change (Polynomial.mapRingHom f) (∏ j, (X - C (roots j))) = _ at hpoly
    rw [map_prod] at hpoly
    refine Eq.trans ?_ hpoly
    apply Finset.prod_congr rfl
    intro j _
    change X - C (f (roots j)) = Polynomial.map f (X - C (roots j))
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

end Q494.Modular

