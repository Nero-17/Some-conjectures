import Q494.EtaFricke
import Q494.EtaFrickeRoot
import Q494.EtaCMJoin

namespace Q494.Eta

theorem cm_from_modular_equation
    (prod : ∀ y : ℂ, (y-actualX (3*cmTau))*(y-actualX (cmTau/3))*
      (y-actualX ((cmTau+1)/3))*(y-actualX ((cmTau+2)/3)) =
      Newton.phi (actualX cmTau) y) :
    actualX cmTau = 36 ∧ 1 / actualX cmTau = 1 / 36 :=
  cm_of_fricke_quotient (fricke_root (quotient_fricke_pow cmTau cmTau_im_pos)) prod

end Q494.Eta
