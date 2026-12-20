import Q494.SchwarzMobius
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.GroupWithZero.Hom

namespace Q494

theorem schwarz_deck {K : Type*} [Field K] [CharZero K]
    (w : K ≃+* K) (d : K →+ K)
    (mul : ∀ x y, d (x*y) = d x*y + x*d y)
    (comm : ∀ x, w (d x) = d (w x))
    (t z a b c e : K) (ht : w t = t)
    (hz : w z = (a*z+b)/(c*z+e))
    (ha : d a = 0) (hb : d b = 0) (hc : d c = 0) (he : d e = 0)
    (hdet : a*e-b*c ≠ 0) (hdz : d z ≠ 0) (hden : c*z+e ≠ 0) :
    w ((t⁻¹)^4 * (schwarzMob d z * (t*(1-12*t-64*t^2))^2)) =
      (t⁻¹)^4 * (schwarzMob d z * (t*(1-12*t-64*t^2))^2) := by
  have hs : w (schwarzMob d z) = schwarzMob d (w z) := by
    simp only [schwarzMob, map_sub, map_div₀, map_mul, map_pow, map_ofNat, comm]
  rw [hz, schwarz_mobius d mul a b c e z ha hb hc he hdet hdz hden] at hs
  simp only [map_mul, map_pow, map_inv₀, map_sub, map_one, map_ofNat, ht, hs]

end Q494
