import Q494.T1InertRootSeries

namespace Q494.Modular
open PowerSeries

variable {R S : Type} [CommRing R] [CommRing S]

theorem inert_map_subst (f : R →+* S) (t A : PowerSeries R) (ht : constantCoeff t = 0) :
    PowerSeries.map f (subst t A) =
      subst (PowerSeries.map f t) (PowerSeries.map f A) := by
  exact PowerSeries.map_subst (h := f) (PowerSeries.HasSubst.of_constantCoeff_zero ht) A

theorem inert_map_at31 (f : R →+* S) (A : PowerSeries R) :
    PowerSeries.map f (inertAt31 A) = inertAt31 (PowerSeries.map f A) := by
  unfold inertAt31
  rw [cuspSubst_apply, cuspSubst_apply, inert_map_subst f (X^31) A (by simp), map_pow, PowerSeries.map_X]

theorem inert_map_branch (f : R →+* S) (ζ : R) (i : Option (ZMod 31)) (A : PowerSeries R) :
    PowerSeries.map f (inertBranch31 ζ i A) = inertBranch31 (f ζ) i (PowerSeries.map f A) := by
  cases i with
  | none =>
    simp only [inertBranch31, cuspSubst_apply]
    rw [inert_map_subst f (X^(31^2 : ℕ)) A (by simp), map_pow, PowerSeries.map_X]
  | some j =>
    simp only [inertBranch31, cuspSubst_apply]
    rw [inert_map_subst f (C (ζ^j.val) * X) A (by simp), map_mul, PowerSeries.map_C,
      map_pow, PowerSeries.map_X]

theorem inert_map_int (f : R →+* S) (A : PowerSeries ℤ) :
    PowerSeries.map f (PowerSeries.map (Int.castRingHom R) A) =
      PowerSeries.map (Int.castRingHom S) A := by
  ext n
  rw [coeff_map,coeff_map,coeff_map]
  exact map_intCast f _

theorem inert_map_root (p : ℕ) (f : R →+* S) (ζ : R)
    (N : PowerSeries ℤ) (U : PowerSeries R) (i : Option (ZMod 31)) :
    PowerSeries.map f (inertRootSeries p ζ N U i) =
      inertRootSeries p (f ζ) N (PowerSeries.map f U) i := by
  unfold inertRootSeries
  rw [map_mul, map_mul, inert_map_branch, inert_map_int, map_pow, inert_map_at31]
  split <;> simp only [map_one, map_pow, map_ofNat]

theorem inert_cusp_N_cast (p : ℕ) (Θ V U : PowerSeries ℤ)
    (hu : Θ * U = 1) :
    PowerSeries.map (Int.castRingHom R)
        (Θ^(p-1) * inertFranelValue (3*(p-1)/4+1) V) *
      (PowerSeries.map (Int.castRingHom R) U)^(p-1) =
      inertFranelValue (3*(p-1)/4+1) (PowerSeries.map (Int.castRingHom R) V) := by
  rw [← map_pow, ← map_mul, mul_right_comm, ← mul_pow, hu, one_pow, one_mul,
    inertFranelValue_map]

end Q494.Modular


