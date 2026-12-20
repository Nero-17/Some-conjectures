import Q494.LocalParamMeromorphic

open Filter Topology

namespace Q494.ParamGerm

theorem poly_ext {ι : Type} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
    (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    {P Q : Polynomial (ring l z)}
    (he : ∀ i, P.map (eval l z i) = Q.map (eval l z i)) : P = Q := by
  apply Polynomial.ext
  intro n
  apply sub_eq_zero.mp
  apply reg_zero h hn
  intro i
  rw [map_sub, ← Polynomial.coeff_map, ← Polynomial.coeff_map, he i, sub_self]

end Q494.ParamGerm
