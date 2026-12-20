import Q494.Inert50Level
import Q494.PhiThetaCM
import Q494.T1InertLevel

namespace Q494.Modular
open Polynomial Q494.Eta

theorem inert50_cm {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord)
    (prod : ∀ y : ℂ, (y-actualX (3*cmTau))*(y-actualX (cmTau/3))*
      (y-actualX ((cmTau+1)/3))*(y-actualX ((cmTau+2)/3)) =
      Newton.phi (actualX cmTau) y)
    {p : ℕ} [Fact p.Prime] (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (m : ℕ) (E : Polynomial cmSixRing)
    (hprod : C ((31 : ℂ)^m) *
      (∏ i : Option (ZMod 31), (X - C (slashEven (p-1) (inertSunN p) (hecke 31 i)
        (cmRadical/10) / sunTheta sunU (cmRadical/10) ^ (p-1)))) =
      C ((31 : ℂ)^m) * (X - C (inertFranelValue p (36 : ℂ)⁻¹))^32 +
        C (p : ℂ) * E.map cmSixRing.subtype) :
    InertHeckeInput p := by
  have ht := (sun_cm_values_of_equation prod).1
  have hx : actualX (cmRadical/10) ≠ 0 := by
    intro hz
    change 1 / actualX (cmRadical/10) = (36 : ℂ)⁻¹ at ht
    rw [hz, div_zero] at ht
    exact (inv_ne_zero (by norm_num : (36 : ℂ) ≠ 0)) ht.symm
  refine inert_from_level_law hp hj (inertSunN p) _ m E sunTheta_cm_ne_zero ?_ ?_ hprod
  · rw [inertSunN_eq p hx, ht]
  · exact inertSunN_level h ((Fact.out : p.Prime).odd_of_ne_two (by omega))

end Q494.Modular
