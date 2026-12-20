import Q494.SchwarzCusp
import Q494.SchwarzJet
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Q494
open PowerSeries

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

set_option maxHeartbeats 1200000 in
theorem schwarz_cusp_pole
    (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (d : L →+ L) (mul : ∀ x y, d (x*y)=d x*y+x*d y)
    (compat : ∀ f, schwarzTheta d (ι X) (ι f) = ι (schwarzEuler f))
    (l : L) (hl : ι X * d l = 1) (ht : d (ι X)=1)
    (R : PowerSeries K) (hz : d (l+ι R) ≠ 0) :
    ∃ N : PowerSeries K, ι N =
      (d (d (d (l+ι R)))/d (l+ι R)-3/2*(d (d (l+ι R))/d (l+ι R))^2) *
      (ι X * franelD (ι X))^2 := by
  have ht0 : ι X ≠ 0 := by intro e; simp [e] at hl
  have hH : ι (schwarzH R) = ι X * d (l+ι R) := by
    rw [schwarzH, map_add, map_one, ← compat, schwarzTheta_apply, map_add, mul_add, hl]
  have hC : ι (C (3/2 : K)) = 3/2 := by
    change (ι.comp C) (3/2 : K) = _
    rw [map_div₀, map_ofNat, map_ofNat]
  have hu : IsUnit (schwarzH R) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [schwarzH, map_add, map_one, ← coeff_zero_eq_constantCoeff_apply,
      schwarzEuler_coeff]
    simp
  obtain ⟨U,hU⟩ := hu.exists_right_inv
  have h := schwarz_jet d mul (ι X) (l+ι R) ht ht0 hz
  dsimp only at h
  refine ⟨(franelD X)^2 * (schwarzK R * schwarzH R -
    C (3/2 : K) * (schwarzJ R)^2) * U^2, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 (hu.map ι).ne_zero)
  rw [← map_pow, ← map_mul, mul_assoc, ← mul_pow, mul_comm U, hU, one_pow, mul_one]
  simp only [schwarzK, schwarzJ, map_sub, map_mul, map_pow, map_ofNat, ← compat,
    hH, hC, franelD, map_one]
  simp only [map_sub] at h
  rw [← h]
  ring

end Q494
