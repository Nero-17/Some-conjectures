import Q494.ModularIndex
import Q494.ModularPole

namespace Q494.Modular

theorem mapped_trace {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [hp : Fact p.Prime]
    (g : R →+* S) (r : Option (ZMod p) → S) (b : ℕ → R) (q u v w t : R)
    (hx : g (q ^ (p - 1)) * r none = g (u * v))
    (hr : ∀ i : ZMod p, r (some i) = g ((p : R) ^ 2 * u * b i.val))
    (hb : (∑ i ∈ Finset.range p, b i) = (p : R) * q * w) :
    (g (q * t)) ^ (p - 1) * (∑ i, r i) =
      g (t ^ (p - 1) * (u * v + (p : R) ^ 3 * q ^ p * u * w)) := by
  have ht : g ((p : R) * q * w) = ∑ i : ZMod p, g (b i.val) := by
    rw [← map_sum, sum_zmod_range (p := p) b, hb]
  have hs (i : ZMod p) : r (some i) = g ((p : R) ^ 2 * u) * g (b i.val) := by
    rw [hr, map_mul]
  have he := clear_trace_pole g (fun i : ZMod p => g (b i.val))
    q u v w p hp.out.pos ht (r none) hx
  rw [Fintype.sum_option, ← map_pow, mul_pow, mul_comm (q ^ (p - 1)),
    map_mul, mul_assoc, map_mul g (t ^ (p - 1))]
  simp_rw [hs]
  rw [he]

end Q494.Modular
