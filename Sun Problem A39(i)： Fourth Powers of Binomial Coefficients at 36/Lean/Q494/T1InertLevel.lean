import Q494.T1InertProduct

namespace Q494.Modular
open Polynomial

theorem inert_from_level_law {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (N : ℂ → ℂ) (θ : ℂ) (m : ℕ) (E : Polynomial cmSixRing) (ht : θ ≠ 0)
    (hv : N (cmRadical/10) = θ ^ (p-1) *
      inertFranelValue (3*(p-1)/4+1) (36 : ℂ)⁻¹)
    (hlaw : ∀ M : IntMat, InW10 1 M →
      slashEven (p-1) N M (fracAct !![1,-3;0,31] (cmRadical/10)) =
        N (fracAct !![1,-3;0,31] (cmRadical/10)))
    (hprod : C ((31 : ℂ)^m) *
      (∏ i : Option (ZMod 31), (X - C (slashEven (p-1) N (hecke 31 i)
        (cmRadical/10) / θ ^ (p-1)))) =
      C ((31 : ℂ)^m) * (X - C (inertFranelValue p (36 : ℂ)⁻¹))^32 +
        C (p : ℂ) * E.map cmSixRing.subtype) :
    InertHeckeInput p := by
  refine inert_from_hecke_product hp hj N θ m E ht hv ?_ ?_ hprod
  · have he := hlaw !![1,1;0,1] (by norm_num [InW10, Matrix.det_fin_two])
    have ht' (z : ℂ) : slashEven (p-1) N !![1,1;0,1] z = N (z+1) := by
      simp [slashEven, fracAct, rowValue, Matrix.det_fin_two]
    rw [ht'] at he
    exact he
  · exact hlaw !![1,0;10,1] (by norm_num [InW10, Matrix.det_fin_two])

end Q494.Modular

