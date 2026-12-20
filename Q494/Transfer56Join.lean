import Q494.Transfer56Actual
import Q494.Schwarz56Final
namespace Q494
open UpperHalfPlane Modular Eta Eta.XCert Filter Function.Periodic PowerSeries Topology

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000

theorem transfer56_join {e : PowerSeries ℤ} (a : CuspIntData e) (he : e * etaB = etaA)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord) :
    ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ) := by
  obtain ⟨P,hdeg,h4,hp,hm,hx⟩ := schwarz56_final h
  exact transfer56_of_poly a he P hdeg h4 hp hm hx
end Q494
