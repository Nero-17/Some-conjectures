import Q494.SunJoin50
import Q494.Split56Final
import Q494.Eta56Join
import Q494.Curve50Germ

namespace Q494.Modular
open Q494.Eta Q494.Eta.XCert PowerSeries
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 300000

theorem sun_from_coefficients {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord)
    (ha : ∀ {e : PowerSeries ℤ} (a : CuspIntData e), e * etaB = etaA →
      ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ)) :
    (∀ p : ℕ, p.Prime → 5 < p → SunUnweighted p) ∧
    (∀ p : ℕ, p.Prime → Odd p → SunWeighted p) ∧
    (∀ n : ℕ, 0 < n → (n : ℤ) ∣ V n) := by
  obtain ⟨e,he,⟨a⟩⟩ := eta50_actual
  have hF := sun_identify_coefficients a (ha a he)
  have hΘ := eta56_theta_mem a he
  have ht := curve50_t_mem a he
  exact sun_join_actual h a hF hΘ ht (split50_final h a he hF hΘ ht)

#print axioms sun_from_coefficients
end Q494.Modular
