import Q494.CurveJetLocal
import Q494.PhiFrob
import Q494.DigitWCoordinate

namespace Q494.CurveJet
open Q494.Newton Q494.CurveValue Q494.PhiEisenstein PowerSeries

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3200000

theorem coeff_unit (p : ℕ) [Fact p.Prime] (hp : 7 < p) : (49152 : ZMod p) ≠ 0 := by
  have h (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn hnp
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using h 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using h 3 (by decide) (by omega)
  rw [show (49152 : ZMod p) = 3 * 2^14 by norm_num]
  exact mul_ne_zero h3 (pow_ne_zero _ h2)

theorem local_from_laurent (p : ℕ) [Fact p.Prime] (hp : 7 < p) (a : CuspData p)
    (t Q : PowerSeries (ZMod (p^2))) (ht : constantCoeff t = 0)
    (hq : constantCoeff Q = 0) (htq : subst t Q = X)
    (hT : subst (Q^p) t = X^p*(1+(p : PowerSeries (ZMod (p^2)))*a.Z))
    (U V : LaurentSeries (ZMod (p^2))) (hU : U.coeff (-1) = 1)
    (hphi : phi U V = 0) (hu : (t : LaurentSeries (ZMod (p^2))) * U = 1)
    (hv : ((subst (X^3) t : PowerSeries (ZMod (p^2))) : LaurentSeries (ZMod (p^2))) * V = 1)
    (hJ : jacDen U V *
        (cuspSubst t ht (PowerSeries.mk (franelCoeff (p^2))) : LaurentSeries (ZMod (p^2))) ^ 2 =
      9 * jacDen V U *
        (cuspSubstThree t ht (PowerSeries.mk (franelCoeff (p^2))) : LaurentSeries (ZMod (p^2))) ^ 2) :
    WeightedJet p := by
  obtain ⟨G,hi,hx,hy⟩ := local_embedding (coeff_unit p hp) U V hU hphi
  have hpos := (Fact.out : p.Prime).pos
  refine local_from_series p hp a G hi
    (algebraMap (PowerSeries (ZMod (p^2))) (LaurentSeries (ZMod (p^2))))
    (laurentExpand p hpos) (expand_substitution p hpos) frobenius_congruence
    t Q ht hq htq hT ?_ ?_ ?_
  · rw [hx]; exact hu
  · rw [hy]; exact hv
  · rw [hx, hy]; exact hJ

theorem double_from_data (p : ℕ) [Fact p.Prime] (hp : 7 < p) (a : CuspData p)
    (S : PowerSeries (ZMod (p^2))) (hs : S^2 = franelD X) (hs0 : constantCoeff S = 1)
    (hparam : (a.V - digitTheta a.V) * PowerSeries.mk (franelCoeff (p^2)) * S = a.V) :
    DoubleW p :=
  digit_W_coordinate p (by omega) a.P a.V a.M a.E a.Z S a.hv a.hdeg a.hV a.htrace a.hexp hs hs0 hparam

end Q494.CurveJet
