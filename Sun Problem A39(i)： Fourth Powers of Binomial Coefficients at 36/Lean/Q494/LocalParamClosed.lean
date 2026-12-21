import Q494.LocalParamActual
import Q494.EtaCMClosed

namespace Q494.Eta.XCert
open PowerSeries

theorem phi_closed {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (b : PowerSeries ℤ) (hbi : b * integralX = 1)
    (U V : LaurentSeries ℂ)
    (hU : ((X * PowerSeries.map (Int.castRingHom ℂ) b : PowerSeries ℂ) : LaurentSeries ℂ)*U = 1)
    (hV : ((PowerSeries.subst (X^3) (X * PowerSeries.map (Int.castRingHom ℂ) b) :
      PowerSeries ℂ) : LaurentSeries ℂ)*V = 1) :
    Newton.phi U V = 0 :=
  actual_phi (phi_triple h) b hbi U V hU hV

end Q494.Eta.XCert
