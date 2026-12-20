import Q494.SchwarzLog

namespace Q494

open PowerSeries

theorem schwarz_embed {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (θ : L →+ L) (mul : ∀ x y, θ (x*y) = θ x*y + x*θ y)
    (compat : ∀ f, θ (ι f) = ι (schwarzEuler f))
    (l : L) (hl : θ l = 1) (F G : PowerSeries K)
    (hF : franelL θ (ι X) (ι F) = 0)
    (hG : franelL θ (ι X) (ι F*l + ι G) = 0) :
    franelL schwarzEuler X F = 0 ∧ schwarzLogL F G = 0 := by
  have ordinary : ι (franelL schwarzEuler X F) = franelL θ (ι X) (ι F) := by
    simp only [franelL, map_sub, map_add, map_mul, map_pow, map_ofNat, compat]
  have logarithmic : ι (schwarzLogL F G) =
      franelL θ (ι X) (ι F*l + ι G) - franelL θ (ι X) (ι F)*l := by
    simp only [schwarzLogL, franelL, map_sub, map_add, map_mul, map_pow,
      map_ofNat, mul, hl, mul_one, compat]
    ring
  constructor
  · apply hi
    rw [ordinary, hF, map_zero]
  · apply hi
    rw [logarithmic, hG, hF, zero_mul, sub_zero, map_zero]

end Q494
