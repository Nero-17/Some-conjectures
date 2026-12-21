import Q494.PhiThetaJoin
import Q494.SunFricke

namespace Q494.Modular
open Q494.Eta

theorem sun_cm_values_of_equation
    (prod : ∀ y : ℂ, (y-actualX (3*cmTau))*(y-actualX (cmTau/3))*
      (y-actualX ((cmTau+1)/3))*(y-actualX ((cmTau+2)/3)) =
      Newton.phi (actualX cmTau) y) :
    sunT sunU (cmRadical/10) = (36:ℂ)⁻¹ ∧ sunH sunU (cmRadical/10) ≠ 0 :=
  sun_cm_values prod sunTheta_cm_ne_zero

end Q494.Modular
