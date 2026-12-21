import Q494.DoubleScalar
import Q494.DoubleODE
import Q494.DoublePE

namespace Q494
open Polynomial

theorem double_lift (p : ℕ) [Fact p.Prime] (hp : 7 < p) (a : ZMod (p^2))
    (ha : doubleRed p a ≠ 0) (hd : franelD (doubleRed p a) ≠ 0)
    (hz : doubleRed p (doubleEval a (franelA p)) = 0) :
    doubleEval a (franelA p) = 0 ∧
    doubleRed p (doubleEval a (franelEuler (franelA p))) = 0 ∧
    doubleRed p (doubleEval a (franelEuler (franelEuler (franelA p)))) ≠ 0 := by
  have hd' : doubleRed p (franelD a) ≠ 0 := by simpa [franelD, map_ofNat] using hd
  refine double_scalar hp _ _ _ _ _ _ hz hd'
    (doubleEval_franelE p (Fact.out : p.Prime) a) ?_
  intro h1
  apply franel_double_nonzero p (by omega) ((doubleRed p).comp (doubleEval a))
    _ _ hz h1
  · simpa only [RingHom.comp_apply, doubleEval_X] using ha
  · simpa [franelD, doubleEval_X, map_ofNat] using hd

end Q494
