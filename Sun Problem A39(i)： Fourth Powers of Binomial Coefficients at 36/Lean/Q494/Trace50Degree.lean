import Q494.DigitTracePrincipalJoin

namespace Q494.Modular
open Filter Function.Periodic UpperHalfPlane
open scoped Topology

theorem trace50_degree (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (hf : (fun z : ℍ => ∑ i : Option (ZMod p),
      traceRoot p (sunH sunU) (hecke p i) (z : ℂ)) ∈ modularPlus principalGroup)
    (hx : (fun z : ℍ => Eta.actualX (z : ℂ)) ∈ modularPlus principalGroup) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ p - 1 ∧ ∀ z : ℍ,
      (∑ i : Option (ZMod p), traceRoot p (sunH sunU) (hecke p i) (z : ℂ)) =
        P.eval (Eta.actualX (z : ℂ)) := by
  have hg := digit_growth p (by omega) (sunH sunU) Eta.XCert.sunH_limit
    (fun z : ℍ => (z : ℂ)) digit_principal_q (fun z => digit_principal_ne (z : ℂ))
  have hl := digit_growth_sum p (by omega) (fun z : ℍ => qParam 1 (z : ℂ))
    (fun z => Eta.actualX (z : ℂ)) (fun z i => traceRoot p (sunH sunU) (hecke p i) (z : ℂ))
    digit_principal_q (Eta.XCert.sunX_limit _ digit_principal_q) hg.1 hg.2
  have hq := Eta.XCert.sunX_limit (fun z : ℍ => (z : ℂ)) digit_principal_q
  have hd := hl.div hq one_ne_zero
  rw [div_one] at hd
  apply digit_principal_of_limit _ hf hx (p - 1) 1
  apply hd.congr'
  filter_upwards [hq.eventually_ne one_ne_zero] with z hz
  apply (div_eq_iff hz).2
  dsimp only
  rw [show qParam 1 (z : ℂ) ^ p = qParam 1 (z : ℂ) ^ (p - 1) * qParam 1 (z : ℂ) by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]]
  ring

end Q494.Modular
