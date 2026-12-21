import Q494.CurveJet
import Q494.CuspSubst
import Q494.DigitSeriesDefs

namespace Q494.CurveJet
open PowerSeries
variable {S D : Type*} [CommRing S] [CommRing D] {p : ℕ}

theorem prefix_sum {K : Type*} [CommRing K] (f : ℕ → K) :
    digitPrefix p f = ∑ n ∈ Finset.range p, C (f n) * X ^ n := by
  ext k
  rw [digitPrefix, coeff_mk, map_sum]
  simp [coeff_C_mul, coeff_X_pow, Finset.mem_range, eq_comm]

theorem prefix_image [NeZero p] (ι : ZMod (p^2) →+* S) (G : S →+* D)
    (σ : PowerSeries (ZMod (p^2)) →+* D) (x : S) (hx : G x = σ X)
    (f : (k : ℕ) → ℕ → ZMod k) :
    G (trunc ι f x) = σ (digitPrefix p (f (p^2))) := by
  have h (c : ZMod (p^2)) : G (ι c) = σ (C c) := by
    rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast, map_natCast, map_natCast]
  simp only [trunc, prefix_sum, map_sum, map_mul, map_pow, hx, h]

theorem descend [NeZero p] (ι : ZMod (p^2) →+* S) (G : S →+* D)
    (hi : Function.Injective G) (q : PowerSeries (ZMod (p^2)) →+* D)
    (t : PowerSeries (ZMod (p^2))) (ht : constantCoeff t = 0)
    (x y R Cs : S) (hx : G x = q t) (hy : G y = q (subst (X^3) t))
    (he : q (cuspSubstThree t ht (digitPrefix p (franelCoeff (p^2)))) =
      G R * (q (cuspSubst t ht (digitPrefix p (franelCoeff (p^2)))) +
        (p : D) * G Cs * q (cuspSubst t ht (digitPrefix p (logCoeff (p^2)))))) :
    trunc ι franelCoeff y = R * (trunc ι franelCoeff x + (p : S) * Cs * trunc ι logCoeff x) := by
  have h1 := prefix_image ι G (q.comp (cuspSubst t ht)) x (by simpa only
    [RingHom.comp_apply, cuspSubst_X] using hx)
  have h3 := prefix_image ι G (q.comp (cuspSubstThree t ht)) y (by simpa only
    [RingHom.comp_apply, cuspSubstThree_X] using hy)
  apply hi
  rw [map_mul, map_add, map_mul, map_mul, map_natCast, h1, h1, h3]
  exact he

end Q494.CurveJet
