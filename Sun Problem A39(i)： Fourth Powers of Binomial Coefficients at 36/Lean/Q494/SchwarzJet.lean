import Q494.SchwarzL

namespace Q494

theorem schwarz_jet {K : Type*} [Field K] [CharZero K]
    (d : K →+ K) (mul : ∀ x y, d (x * y) = d x * y + x * d y)
    (t z : K) (ht : d t = 1) (ht0 : t ≠ 0) (hz : d z ≠ 0) :
    let H := t * d z
    let J := schwarzTheta d t H - H
    let L := schwarzTheta d t J - 2 * J
    (d (d (d z)) / d z - 3 / 2 * (d (d z) / d z)^2) * t^2 * H^2 =
      L * H - 3 / 2 * J^2 := by
  have hJ : schwarzTheta d t (t * d z) - t * d z = t^2 * d (d z) := by
    rw [schwarzTheta_apply, mul t (d z), ht]
    ring
  have hL : schwarzTheta d t (t^2 * d (d z)) - 2 * (t^2 * d (d z)) =
      t^3 * d (d (d z)) := by
    rw [schwarzTheta_apply, mul (t^2) (d (d z)), pow_two, mul t t, ht]
    ring
  dsimp only
  rw [hJ, hL]
  field_simp [hz, ht0]
  <;> ring

end Q494
