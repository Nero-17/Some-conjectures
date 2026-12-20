import Q494.T1InertSpecialize
import Q494.ModularInertPoly
import Q494.CuspSubst

namespace Q494.Modular

open PowerSeries
noncomputable section

variable {R K : Type} [CommRing R] [Field K]

def inertAt31 : PowerSeries R →+* PowerSeries R :=
  cuspSubst (X^31) (by simp)

def inertBranch31 (ζ : R) (i : Option (ZMod 31)) : PowerSeries R →+* PowerSeries R :=
  match i with
  | none => cuspSubst (X^(31^2 : ℕ)) (by simp)
  | some j => cuspSubst (C (ζ^j.val) * X) (by simp)

def inertRootSeries (p : ℕ) (ζ : R) (N : PowerSeries ℤ) (U : PowerSeries R)
    (i : Option (ZMod 31)) : PowerSeries R :=
  (if i = none then (31 : PowerSeries R)^(2*(p-1)) else 1) *
    inertBranch31 ζ i (PowerSeries.map (Int.castRingHom R) N) * (inertAt31 U)^(p-1)

theorem inertBranch_map_one (p : ℕ) [CharP K p] (f : R →+* K)
    (N D : PowerSeries ℤ) (hN : N = 1 + (p : PowerSeries ℤ)*D)
    (g : PowerSeries R →+* PowerSeries R) :
    PowerSeries.map f (g (PowerSeries.map (Int.castRingHom R) N)) = 1 := by
  have hz : (p : PowerSeries K) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (C : K →+* PowerSeries K)
      (CharP.cast_eq_zero K p)
  rw [hN]
  simp only [map_add, map_one, map_mul, map_natCast, hz, zero_mul, add_zero]

theorem inertRootSeries_map (p : ℕ) [Fact p.Prime] [CharP K p]
    (φ : ZMod p →+* K) (f : R →+* K) (hn : (31 : K) ≠ 0)
    (ζ : R) (N D : PowerSeries ℤ) (hN : N = 1 + (p : PowerSeries ℤ)*D)
    (T U : PowerSeries R)
    (hA : PowerSeries.map (Int.castRingHom R) N * U^(p-1) =
      inertFranelValue (3*(p-1)/4+1) T)
    (i : Option (ZMod 31)) :
    PowerSeries.map f (inertRootSeries p ζ N U i) =
      PowerSeries.map f (inertAt31 (inertFranelValue p T)) := by
  have h31 : (31 : PowerSeries K)^(p-1) = 1 := by
    simpa only [map_pow, map_ofNat, map_one] using congrArg (C : K →+* PowerSeries K)
      (inert_factors31 (p := p) hn).1
  have hc : PowerSeries.map f (if i = none then (31 : PowerSeries R)^(2*(p-1)) else 1) = 1 := by
    split
    · rw [map_pow, map_ofNat, Nat.mul_comm 2, pow_mul, h31, one_pow]
    · exact map_one _
  rw [inertRootSeries, map_mul, map_mul, hc, one_mul,
    inertBranch_map_one p f N D hN, one_mul]
  have ha := congrArg (PowerSeries.map f) (congrArg (inertAt31 (R := R)) hA)
  rw [map_mul, map_pow, map_mul, inertBranch_map_one p f N D hN, one_mul] at ha
  rw [ha, inertFranelValue_map, inertFranelValue_map, inertFranelValue_map,
    inertFranelValue_map]
  simpa only [franelCoeff, inertFranelValue, map_sum, map_natCast, map_pow] using
    inert_truncation p ((C : K →+* PowerSeries K).comp φ) (PowerSeries.map f (inertAt31 T))

end
end Q494.Modular
