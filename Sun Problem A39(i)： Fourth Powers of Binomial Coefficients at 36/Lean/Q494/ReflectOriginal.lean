import Q494.ReflectFull
import Q494.DougallOriginal

namespace Q494

theorem prime_V_of_five_four (hd : DougallFiveFour) {p : ℕ} (hp : p.Prime) (h : 7 < p)
    (Q : ZMod (p^2)) (hq : (36 : ZMod (p^2))^(p-1) = 1 + (p : ZMod (p^2))*Q) :
    (V p : ZMod (p^2)) = (1 + (p : ZMod (p^2))*Q) *
      (-(4 * franelJet (p^2) p 1 franelCoeff + franelJet (p^2) p 0 franelCoeff) +
        (p : ZMod (p^2)) * (4 * franelJet (p^2) p 1 logCoeff + franelJet (p^2) p 0 logCoeff) +
        4 * (p : ZMod (p^2)) * franelJet (p^2) p 0 franelCoeff) +
        4 * (p : ZMod (p^2)) * (jacobiSym 10 p : ZMod (p^2)) :=
  prime_V_reflection (paule_schneider_of_five_four hd) hp h Q hq

end Q494
