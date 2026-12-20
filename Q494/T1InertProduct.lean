import Q494.T1InertReduction
import Q494.ModularLevel

namespace Q494.Modular
open Polynomial

theorem inert_coset_28 (k : ℕ) (N : ℂ → ℂ) (z : ℂ)
    (ht : N (fracAct !![1,-3;0,31] z + 1) = N (fracAct !![1,-3;0,31] z)) :
    slashEven k N (hecke 31 (some 28)) z = slashEven k N !![1,-3;0,31] z := by
  have he : hecke 31 (some 28) = !![1,28;0,31] := by
    simp only [hecke]
    rw [show (28 : ZMod 31).val = 28 by decide]
    norm_num
  have hq : fracAct !![1,28;0,31] z = fracAct !![1,-3;0,31] z + 1 := by
    norm_num [fracAct, rowValue]
    <;> ring
  rw [he, slashEven, slashEven, hq, ht]
  norm_num [Matrix.det_fin_two, rowValue]

theorem inert_from_hecke_product {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (N : ℂ → ℂ) (θ : ℂ) (m : ℕ) (E : Polynomial cmSixRing) (ht : θ ≠ 0)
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
        C (p : ℂ) * E.map cmSixRing.subtype) :
    InertHeckeInput p := by
  refine inert_from_remainder hp hj N θ m E ht hv hinv ?_
  rw [← hprod, eval_mul, eval_prod]
  refine mul_eq_zero_of_right _ ?_
  apply Finset.prod_eq_zero (Finset.mem_univ (some (28 : ZMod 31)))
  rw [eval_sub, eval_X, eval_C, inert_coset_28 _ _ _ htrans, sub_self]

end Q494.Modular


