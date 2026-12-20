import Q494.ModularRotation
import Q494.ModularTrace

namespace Q494.Modular

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Clearing the pole requires only one copy of q^(p-1), independent of
the elementary symmetric degree. The integer rotation product is for
h(z)=z^p/H(z), hence the remaining finite factor is p² times H(q)/q. -/
theorem clear_rotation_pole {ι : Type*} [Fintype ι] (f : R →+* S)
    (hf : Function.Injective f) (b : ι → S) (P : R[X])
    (h : (∏ i, (1 - C (b i) * X)) = P.map f)
    (q u v w : R) (p : ℕ) (ht : f ((p : R)*q*w) = ∑ i, b i)
    (x : S) (hx : f (q^(p-1)) * x = f (u*v)) :
    ∃ E : R[X], C (f (q^(p-1))) * ((1 - C x * X) *
      ∏ i, (1 - C (f ((p : R)^2*u) * b i) * X)) =
      Polynomial.map f (C (q^(p-1)) -
        C (u*v + (p : R)^3 * q^(p-1) * q * u * w) * X +
        C ((p : R)^2) * E) := by
  obtain ⟨Q,hQ⟩ := rotation_tail f hf b P h
  obtain ⟨A,hA⟩ := rotation_descent f b Q hQ ((p : R)^2*u) 0 _ ht
  rw [map_zero, map_zero, zero_mul, sub_zero, one_mul] at hA
  refine ⟨C u * ((C (q^(p-1)) - C (u*v) * X) * A +
      C (u*v) * C ((p : R)*q*w) * X^2), ?_⟩
  have hclear : C (f (q^(p-1))) * (1 - C x * X) =
      C (f (q^(p-1))) - C (f (u*v)) * X := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, hx]
  rw [hA, ← mul_assoc, hclear]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, map_add, map_zero, map_mul, map_pow]
  ring

/-- The trace specialization lies in the integral power series ring
after one pole is cleared. Its correction starts at q^p. -/
theorem clear_trace_pole {ι : Type*} [Fintype ι] (f : R →+* S)
    (b : ι → S) (q u v w : R) (p : ℕ) (hp : 0 < p)
    (ht : f ((p : R)*q*w) = ∑ i, b i)
    (x : S) (hx : f (q^(p-1)) * x = f (u*v)) :
    f (q^(p-1)) * (x + ∑ i, f ((p : R)^2*u) * b i) =
      f (u*v + (p : R)^3 * q^p * u * w) := by
  rw [mul_add, hx, ← Finset.mul_sum, ← ht, ← map_mul, ← map_mul, ← map_add]
  congr 1
  have e : q^(p-1)*q = q^p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [← e]
  ring

end Q494.Modular

