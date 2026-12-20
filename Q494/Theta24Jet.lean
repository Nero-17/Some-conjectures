import Q494.Theta24CertJoin
import Q494.Theta24Numerator
import Q494.Theta24Tail
import Q494.Theta24Deriv

set_option maxHeartbeats 1200000

open Filter Topology
noncomputable section
namespace Q494
open Eta Eta.Theta24Cert

theorem thetaEuler_jet (m : ℕ) (hm : 0 < m) :
    thetaJet (thetaEuler m hm) = prodEuler (thetaJet thetaQ) m := by
  obtain ⟨g, hg, he⟩ := etaEuler_tail19 hm
  let b : thetaAnalytic := ⟨g, hg⟩
  have h : thetaJet (thetaEuler m hm) =
      thetaJet (prodEuler thetaQ m + thetaQ^19*b) := by
    apply thetaJet_of_eventuallyEq
    filter_upwards [he] with q hq
    have hprod : (prodEuler thetaQ m).val q =
        ∏ i ∈ Finset.range 19, (1 - q^(m*(i+1))) := by
      let ev := (Pi.evalRingHom (fun _ : ℂ => ℂ) q).comp thetaAnalytic.subtype
      change ev (prodEuler thetaQ m) = _
      simp only [prodEuler, map_prod, map_sub, map_one, map_pow]
      rfl
    change etaEuler q m = (prodEuler thetaQ m).val q + q^19*g q
    rwa [hprod]
  rw [h, map_add, map_mul, map_pow, thetaJet_nil, zero_mul, add_zero]
  simp only [prodEuler, map_prod, map_sub, map_one, map_pow]

theorem thetaJet_identity :
    thetaJet (thetaNum^24) = thetaJet ((thetaXNum * (thetaA*thetaB))^18) := by
  have h := theta24_cleared thetaJet_nil thetaJetDeriv thetaJetDeriv_mul
    thetaJetDeriv_q (thetaJet thetaA) (thetaJet thetaB)
    (by simp only [thetaA, map_pow, map_mul, thetaEuler_jet])
    (by simp only [thetaB, map_pow, map_mul, thetaEuler_jet])
  rw [show thetaNum^24 = (thetaNum^4)^6 by ring,
    show (thetaXNum*(thetaA*thetaB))^18 = ((thetaXNum*(thetaA*thetaB))^3)^6 by ring]
  simp only [thetaNum, thetaXNum, map_pow, map_mul, map_add, map_sub, map_ofNat,
    ← thetaJetDeriv_apply]
  exact congrArg (fun a : ThetaJet => a^6) h

theorem thetaJet_vanishing :
    Tendsto (fun q : ℂ =>
      (thetaNum.val q ^ 24 - (thetaXNum.val q * (thetaA.val q * thetaB.val q))^18) / q^18)
      (𝓝[≠] 0) (𝓝 0) :=
  thetaJet_limit thetaJet_identity

end Q494

