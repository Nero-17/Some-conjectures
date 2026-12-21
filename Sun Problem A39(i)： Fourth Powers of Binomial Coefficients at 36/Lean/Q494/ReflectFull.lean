import Q494.ReflectJoin
import Q494.ReflectU
import Q494.ReflectCentral
import Q494.ReflectDougall
import Q494.ReflectUnits

namespace Q494

theorem prime_U_reflection {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    (U p : ZMod (p^2)) = (36 : ZMod (p^2))^(p-1) *
      (franelJet (p^2) p 0 franelCoeff - (p : ZMod (p^2))*franelJet (p^2) p 0 logCoeff) := by
  obtain ⟨hu,h36,_⟩ := reflect_units p hp h
  exact U_jet_reflection p hu h36

theorem prime_V_reflection (hps : PauleSchneider) {p : ℕ} (hp : p.Prime) (h : 7 < p)
    (Q : ZMod (p^2)) (hq : (36 : ZMod (p^2))^(p-1) = 1 + (p : ZMod (p^2))*Q) :
    (V p : ZMod (p^2)) = (1 + (p : ZMod (p^2))*Q) *
      (-(4 * franelJet (p^2) p 1 franelCoeff + franelJet (p^2) p 0 franelCoeff) +
        (p : ZMod (p^2)) * (4 * franelJet (p^2) p 1 logCoeff + franelJet (p^2) p 0 logCoeff) +
        4 * (p : ZMod (p^2)) * franelJet (p^2) p 0 franelCoeff) +
        4 * (p : ZMod (p^2)) * (jacobiSym 10 p : ZMod (p^2)) := by
  obtain ⟨hu,h36,_⟩ := reflect_units p hp h
  exact V_jet_reflection p Q _ hu h36 hq (reflect_dougall hps p hu) (reflect_central hp h h36)

end Q494
