import Q494.DoubleLift
import Q494.DoubleLog
import Q494.DoubleJet
import Q494.DoubleSymbol
import Q494.Wronskian

namespace Q494
open Polynomial

def DoubleW (p : ℕ) : Prop :=
  let A := (franelA p).map (Int.castRingHom (ZMod p))
  A^2 + A * doubleTheta p (doubleLog p) - doubleLog p * doubleTheta p A =
    A * franelD X ^ ((p-1)/2)

private theorem double_point (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    let a := doubleRed p ((36 : ZMod (p^2))⁻¹)
    a ≠ 0 ∧ franelD a ≠ 0 ∧ (franelD a)^((p-1)/2) = (jacobiSym 2 p : ZMod p) := by
  apply double_symbol hp
  simpa [map_ofNat] using congrArg (doubleRed p) (reflect_units p Fact.out hp).2.1

private theorem double_eval_D (p : ℕ) (x : ZMod p) :
    (franelD (X : (ZMod p)[X])).eval x = franelD x := by
  rw [← doubleEvalRing_apply]
  simp only [franelD, map_sub, map_mul, map_one, map_ofNat, map_pow, doubleEvalRing_apply x X, eval_X]

set_option maxHeartbeats 1200000 in
theorem double_wronskian_at36 (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (hw : DoubleW p) : WronskianAt36 p := by
  have he := congrArg (Polynomial.evalRingHom (doubleRed p ((36 : ZMod (p^2))⁻¹))) hw
  simp only [doubleEvalRing_apply, eval_sub, eval_add, eval_mul, eval_pow,
    doubleTheta_map, double_map_eval, doubleEval_franelA, doubleEval_franelEulerA,
    doubleLog_eval, doubleTheta_doubleLog_eval, double_eval_D, (double_point p hp).2.2] at he
  unfold WronskianAt36
  rw [mul_assoc (p : ZMod (p^2)) _ (jacobiSym 2 p : ZMod (p^2))]
  apply sub_eq_zero.mp
  rw [← mul_sub]
  apply doubleRed_mul
  simp only [map_sub, map_add, map_mul, map_pow, map_intCast, he, sub_self]

set_option maxHeartbeats 1600000 in
theorem double_inert_values (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (hw : DoubleW p) (hz : doubleRed p (franelJet (p^2) p 0 franelCoeff) = 0) :
    InertValues p := by
  obtain ⟨ha, hd, hs⟩ := double_point p hp
  rw [← doubleEval_franelA] at hz
  obtain ⟨hA,h1,h2⟩ := double_lift p hp _ ha hd hz
  have h := wronskian_double (doubleTheta p) (doubleTheta_mul p)
    (Polynomial.evalRingHom (doubleRed p ((36 : ZMod (p^2))⁻¹)))
    ((franelA p).map (Int.castRingHom (ZMod p))) (doubleLog p) (franelD X) p hw
    (by simpa only [doubleEvalRing_apply, double_map_eval] using hz)
    (by simpa only [doubleEvalRing_apply, doubleTheta_map, double_map_eval] using h1)
    (by simpa only [doubleEvalRing_apply, doubleTheta_map, double_map_eval] using h2)
  simp only [doubleEvalRing_apply, doubleLog_eval, doubleTheta_doubleLog_eval,
    double_eval_D, hs] at h
  rw [doubleEval_franelA] at hA
  refine ⟨hA, doubleRed_mul h.1, ?_⟩
  rw [neg_mul, ← mul_neg]
  apply sub_eq_zero.mp
  rw [← mul_sub]
  apply doubleRed_mul
  rw [map_sub, map_neg, map_intCast, h.2, sub_self]

end Q494
