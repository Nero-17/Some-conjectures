import Q494.T1SplitDescent
import Q494.T1CMReduction

namespace Q494.Modular
open Polynomial

/-- Evaluating a scalar trace is independent of the sign of the CM lift. -/
theorem splitHeckeInput_specialize {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (P : Polynomial cmSixRing) (T : cmSixRing)
    (hp : P.map cmSixRing.subtype =
      ∏ i : Option (ZMod p), (X - C (traceRoot p H (hecke p i) (cmRadical/10))))
    (hd : C ((p : cmSixRing)^2) ∣ P - (X^(p+1) - C T * X^p))
    (n : ℕ) (b : ℤ) (hb : (T : ℂ)*6^n = (b : ℂ))
    (ht : (b : ZMod (p^2)) = (36 : ZMod (p^2))^(p-1) *
      (franelJet (p^2) p 0 franelCoeff - (p : ZMod (p^2))*franelJet (p^2) p 0 logCoeff) *
      6^n) :
    ∃ t a, SplitHeckeInput p t a := by
  apply split_from_descended_polynomial h H hh hs cmSixRing cmSixRadical rfl P T hp hd
  intro r hr
  obtain ⟨f,hf⟩ := cmReduction p h r hr
  refine ⟨f,hf,?_⟩
  have he : T * 6^n = (b : cmSixRing) := by
    apply Subtype.ext
    change cmSixRing.subtype (T * 6^n) = cmSixRing.subtype (b : cmSixRing)
    rw [map_mul,map_pow,map_ofNat,map_intCast]
    exact hb
  have e := congrArg f he
  rw [map_mul,map_pow,map_ofNat,map_intCast,ht] at e
  exact ((cmSixUnit p h).pow n).mul_right_cancel e

end Q494.Modular
