import Mathlib

namespace Q494.Modular

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Reverse polynomials allow descent before multiplication by p².
The polynomial Q is the positive-degree tail of the unscaled rotation
product after its constant coefficient 1 is removed. -/
theorem rotation_descent {ι : Type*} [Fintype ι] (f : R →+* S)
    (b : ι → S) (Q : R[X])
    (hQ : (∏ i, (1 - C (b i) * X)) = 1 + X * Q.map f)
    (d x t : R) (ht : f t = ∑ i, b i) :
    ∃ E : R[X], (1 - C (f x) * X) * (∏ i, (1 - C (f d * b i) * X)) =
      Polynomial.map f (1 - C (x + d*t) * X + C d * E) := by
  let φ : S[X] →+* S[X] := Polynomial.eval₂RingHom C (C (f d) * X)
  let ψ : R[X] →+* R[X] := Polynomial.eval₂RingHom C (C d * X)
  have e (P : R[X]) : φ (P.map f) = (ψ P).map f := by
    induction P using Polynomial.induction_on' with
    | add A B ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp [φ, ψ, Polynomial.map_mul, Polynomial.map_pow]
  have h := congrArg φ hQ
  rw [map_prod, map_add, map_one, map_mul, e] at h
  have hX : φ X = C (f d) * X := by simp [φ]
  have hC (a : S) : φ (C a) = C a := by simp [φ]
  have step (i : ι) : φ (1 - C (b i) * X) = 1 - C (f d * b i) * X := by
    rw [map_sub, map_one, map_mul, hX, hC, map_mul]
    ring
  simp_rw [step, hX] at h
  refine ⟨(1 - C x * X) * X * ψ Q + C t * X, ?_⟩
  rw [h]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, map_mul, map_add]
  ring

end Q494.Modular

namespace Q494.Modular

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

theorem rotation_tail {ι : Type*} [Fintype ι] (f : R →+* S) (hf : Function.Injective f)
    (b : ι → S) (P : R[X]) (h : (∏ i, (1 - C (b i) * X)) = P.map f) :
    ∃ Q : R[X], (∏ i, (1 - C (b i) * X)) = 1 + X * Q.map f := by
  have h0 : P.coeff 0 = 1 := by
    apply hf
    rw [← Polynomial.coeff_map, ← h, map_one]
    change Polynomial.constantCoeff (∏ i, (1 - C (b i) * X)) = 1
    simp [map_prod]
  have hd : X ∣ P - 1 := by
    rw [Polynomial.X_dvd_iff]
    simp [h0]
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨Q, ?_⟩
  rw [h, show P = 1 + X * Q by linear_combination hQ, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X]

end Q494.Modular
