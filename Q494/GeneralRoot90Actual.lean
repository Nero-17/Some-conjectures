import Q494.GeneralRoot90
import Q494.SunFinal

namespace Q494.Modular
open Q494.Eta Q494.Eta.XCert Polynomial

set_option maxHeartbeats 3800000 in
theorem generalRoot90_actual {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    {K : Type*} [Field K] [CharP K p] (f : ZMod p →+* K) (x : K)
    (hx : (((franelA p).map (Int.castRingHom (ZMod p))).map f).eval x = 0) :
    ((doubleLog p).map f).eval x = 0 := by
  obtain ⟨e,he,⟨a⟩⟩ := eta50_actual
  have hF := sun_identify_coefficients a (transfer56_join a he h)
  exact generalRoot90 p f (split50_final h a he hF (eta56_theta_mem a he)
    (curve50_t_mem a he) p hp).2.1 x hx

#print axioms generalRoot90_actual
end Q494.Modular
