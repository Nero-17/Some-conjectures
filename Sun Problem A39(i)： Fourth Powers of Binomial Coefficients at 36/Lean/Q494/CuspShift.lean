import Q494.CuspChange
import Q494.CurveJetProof

namespace Q494.CurveJet
open PowerSeries

theorem cusp_shift (p : ℕ) [Fact p.Prime] (d : CuspData p)
    (Q t : PowerSeries (ZMod (p^2))) (hq : constantCoeff Q = 0)
    (ht : constantCoeff t = 0) (htq : subst t Q = X)
    (hT : subst (Q^p) t = X^p*(1+(p : PowerSeries (ZMod (p^2)))*d.Z))
    (f : PowerSeries (ZMod (p^2))) :
    subst (X^p) (cuspSubst t ht f) =
      cuspSubst t ht (subst (X^p*(1+(p : PowerSeries (ZMod (p^2)))*d.Z)) f) := by
  have hp := (Fact.out : p.Prime).pos
  have hpx : constantCoeff ((X : PowerSeries (ZMod (p^2)))^p) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow hp.ne']
  have hpq : constantCoeff (Q^p) = 0 := by rw [map_pow, hq, zero_pow hp.ne']
  have h0 : constantCoeff (X^p*(1+(p : PowerSeries (ZMod (p^2)))*d.Z)) = 0 := by
    rw [map_mul,hpx,zero_mul]
  rw [← cuspSubst_apply _ hpx, cusp_comp, ← cuspSubst_apply _ h0, cusp_comp,
    ← hT, ← cuspSubst_apply _ hpq, cusp_comp, map_pow, cuspSubst_apply _ ht Q, htq,
    cuspSubst_apply]

theorem cusp_shift_three (p : ℕ) [Fact p.Prime] (d : CuspData p)
    (Q t : PowerSeries (ZMod (p^2))) (hq : constantCoeff Q = 0)
    (ht : constantCoeff t = 0) (htq : subst t Q = X)
    (hT : subst (Q^p) t = X^p*(1+(p : PowerSeries (ZMod (p^2)))*d.Z))
    (f : PowerSeries (ZMod (p^2))) :
    subst (X^p) (cuspSubstThree t ht f) =
      cuspSubstThree t ht (subst (X^p*(1+(p : PowerSeries (ZMod (p^2)))*d.Z)) f) := by
  have hpx : constantCoeff ((X : PowerSeries (ZMod (p^2)))^p) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow (Fact.out : p.Prime).ne_zero]
  rw [cuspSubstThree, RingHom.comp_apply, RingHom.comp_apply,
    ← cusp_shift p d Q t hq ht htq hT, ← cuspSubst_apply _ hpx, ← cuspSubst_apply _ hpx,
    cusp_comp, cusp_comp, map_pow, cuspSubst_X, map_pow, cuspSubst_X,
    ← pow_mul, ← pow_mul, Nat.mul_comm p 3]

end Q494.CurveJet
