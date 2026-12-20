import Q494.ModularRegular
import Q494.ModularLaurentJoin

namespace Q494.Modular
open Polynomial

/-- Clear the unique polar factor before taking the product. All
quantities then lie in power series rings, without inverting q. -/
theorem integral_rotation_product {R S : Type*} [CommRing R] [CommRing S]
    {ι : Type*} [Fintype ι] (f : R →+* S)
    (hf : Function.Injective f) (b : ι → S) (P : R[X])
    (h : (∏ i, (1 - C (b i) * X)) = P.map f)
    (q u v w : R) (p : ℕ) (ht : f ((p : R)*q*w) = ∑ i, b i) :
    ∃ E : R[X], (C (f (q^(p-1))) - C (f (u*v)) * X) *
      (∏ i, (1 - C (f ((p : R)^2*u) * b i) * X)) =
      Polynomial.map f (C (q^(p-1)) -
        C (u*v + (p : R)^3 * q^(p-1) * q * u * w) * X +
        C ((p : R)^2) * E) := by
  obtain ⟨Q,hQ⟩ := rotation_tail f hf b P h
  obtain ⟨A,hA⟩ := rotation_descent f b Q hQ ((p : R)^2*u) 0 _ ht
  rw [map_zero, map_zero, zero_mul, sub_zero, one_mul] at hA
  refine ⟨C u * ((C (q^(p-1)) - C (u*v) * X) * A +
      C (u*v) * C ((p : R)*q*w) * X^2), ?_⟩
  rw [hA]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_zero, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, map_add, map_zero, map_mul, map_pow]
  ring

theorem regular_high_coefficients {p : ℕ} {ζ : ℂ} (hp : 1 < p)
    (hz : IsPrimitiveRoot ζ p) (a u v : PowerSeries ℤ)
    (f : PowerSeries ℤ →+* PowerSeries ℂ) (hf : Function.Injective f)
    (hX : f PowerSeries.X = PowerSeries.X^p)
    (hw : f (traceExtract p a) = traceAtPower p (traceExtract p a))
    (P : Polynomial (PowerSeries ℤ))
    (h : (∏ i ∈ Finset.range p, (1 - C (regularRotation p ζ a i) * X)) = P.map f)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ y : PowerSeries ℤ, ((C (f (PowerSeries.X^(p-1))) - C (f (u*v)) * X) *
      (∏ i ∈ Finset.range p, (1 - C (f ((p : PowerSeries ℤ)^2*u) *
          regularRotation p ζ a i) * X))).coeff k = f ((p : PowerSeries ℤ)^2 * y) := by
  have ht := regularRotation_witness hp hz a f hX hw
  rw [← Fin.prod_univ_eq_prod_range] at h ⊢
  rw [← Fin.sum_univ_eq_sum_range] at ht
  obtain ⟨E,e⟩ := integral_rotation_product f hf
    (fun i : Fin p => regularRotation p ζ a i.val) P h PowerSeries.X u v
    (traceExtract p a) p ht
  exact ⟨_,high_coefficient_descent f _ _ _ _ E e k hk⟩

end Q494.Modular

