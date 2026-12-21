import Q494.T1InertN
import Q494.T1InertRootSeries

namespace Q494.Modular
open PowerSeries

theorem inert50Series (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {R K : Type} [CommRing R] [Field K] [CharP K p]
    (φ : ZMod p →+* K) (f : R →+* K) (hn : (31 : K) ≠ 0)
    (ζ : R) (Θ T U : PowerSeries ℤ)
    (hΘ : constantCoeff Θ = 1) (hT : constantCoeff T = 0)
    (hF : Θ = PowerSeries.subst T (PowerSeries.mk franelFourth))
    (hU : Θ * U = 1) (i : Option (ZMod 31)) :
    PowerSeries.map f (inertRootSeries p ζ
      (Θ^(p-1) * inertFranelValue (3*(p-1)/4+1) T)
      (PowerSeries.map (Int.castRingHom R) U) i) =
      PowerSeries.map f (inertAt31 (inertFranelValue p
        (PowerSeries.map (Int.castRingHom R) T))) := by
  obtain ⟨D, hD⟩ := inertN_congr p hp Θ T hΘ hT hF
  refine inertRootSeries_map p φ f hn ζ _ D hD _ _ ?_ i
  rw [map_mul, map_pow, inertFranelValue_map, mul_right_comm, ← mul_pow,
    ← map_mul, hU, map_one, one_pow, one_mul]

end Q494.Modular
