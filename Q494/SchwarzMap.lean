import Q494.SchwarzPoly
import Mathlib.RingTheory.PowerSeries.Basic

namespace Q494
open Polynomial
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

private theorem schwarz_eval_map (f : K →+* L) (P : Polynomial K) (u : K) :
    (P.map f).eval (f u) = f (P.eval u) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add, hp, hq, map_add]
  | monomial n a => simp [Polynomial.eval_monomial]

private theorem schwarz_eval_coe (ι : PowerSeries K →+* L) (P : Polynomial K) :
    (P.map (ι.comp PowerSeries.C)).eval (ι PowerSeries.X) = ι (P : PowerSeries K) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, eval_add, hp, hq, Polynomial.coe_add, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [RingHom.comp_apply]

set_option maxHeartbeats 1000000 in
theorem schwarz_parts_of_map (ι : PowerSeries K →+* L) (S : L) (P : Polynomial K)
    (ht : ι PowerSeries.X ≠ 0) (hd : franelD (ι PowerSeries.X) ≠ 0)
    (hpoly : S*(ι PowerSeries.X*franelD (ι PowerSeries.X))^2 = ι (P : PowerSeries K))
    (hdeg : P.natDegree ≤ 4)
    (ha : PowerSeries.coeff 0 (P : PowerSeries K) = 1/2)
    (hb : PowerSeries.coeff 1 (P : PowerSeries K) = 4-12)
    (he : P.coeff 4 = (15/32)*64^2)
    (hp : P.eval (1/16) = (3/8)*((1/16)*(-12-128*(1/16)))^2)
    (hm : P.eval (-1/4) = (3/8)*((-1/4)*(-12-128*(-1/4)))^2) :
    SchwarzParts (ι PowerSeries.X) S ((1-0^2)/2) ((1-(1/2)^2)/2)
      ((1-(1/2)^2)/2) 4 ((1-(1/4)^2)/2) := by
  let f : K →+* L := ι.comp PowerSeries.C
  rw [Polynomial.coeff_coe] at ha hb
  refine schwarz_parts_of_poly _ S (P.map f) ht hd
    (hpoly.trans (schwarz_eval_coe ι P).symm) (natDegree_map_le.trans hdeg) ?_ ?_ ?_ ?_ ?_
  · rw [coeff_map, ha]
    simp [map_ofNat]
  · rw [coeff_map, hb]
    simp [map_ofNat]
  · rw [coeff_map, he]
    simp [map_ofNat]
  · have h := schwarz_eval_map f P (1/16)
    rw [hp] at h
    simpa [map_ofNat] using h
  · have h := schwarz_eval_map f P (-1/4)
    rw [hm] at h
    simpa [map_ofNat] using h

end Q494
