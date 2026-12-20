import Q494.SchwarzMobius

namespace Q494

theorem schwarz_chain {K : Type*} [Field K] [CharZero K]
    (D E : K →+ K) (mulD : ∀ x y, D (x * y) = D x * y + x * D y)
    (_mulE : ∀ x y, E (x * y) = E x * y + x * E y)
    (t y : K) (chain : ∀ x, D x = D t * E x)
    (ht : D t ≠ 0) (hy : E y ≠ 0) :
    schwarzMob D y = schwarzMob E y * (D t)^2 + schwarzMob D t := by
  unfold schwarzMob
  rw [chain y]
  simp only [mulD, map_add, chain (E y), chain (E (E y))]
  field_simp
  <;> ring

end Q494
