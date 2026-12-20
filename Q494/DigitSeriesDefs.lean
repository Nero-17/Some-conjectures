import Q494.T2Transport

namespace Q494

def digitSparse {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun k => if p ∣ k then f (k/p) else 0

def digitPrefix {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun k => if k < p then f k else 0

end Q494
