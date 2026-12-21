import Q494.T1InertCusp
import Q494.ModularLaurentFinal
import Q494.ModularInertPoly

namespace Q494.Modular

variable {S : Subring ℂ} {K : Type} [Field K]

def inertKernel (f : S →+* K) : AddSubgroup ℂ where
  carrier := {z | ∃ a : S, S.subtype a = z ∧ f a = 0}
  zero_mem' := ⟨0, map_zero _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact ⟨a+b,map_add _ _ _,by rw [map_add,ha,hb,add_zero]⟩
  neg_mem' := by
    rintro _ ⟨a,rfl,ha⟩
    exact ⟨-a,map_neg _ _,by rw [map_neg,ha,neg_zero]⟩

open PowerSeries in
theorem inert_kernel_triangular (f : S →+* K)
    (u : PowerSeries ℤ) (hu : constantCoeff u = 1)
    (a : ℕ → ℂ) (N : ℕ) (g : PowerSeries S)
    (h0 : constantCoeff ((X : PowerSeries ℂ)^31) = 0)
    (hg : PowerSeries.map f g = 0)
    (h : cuspSubst (X^31) h0 (∑ i ∈ Finset.range N,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) u)^i) =
      PowerSeries.map S.subtype g) :
    ∀ n < N, a n ∈ inertKernel f := by
  apply modular_triangular u hu a N (inertKernel f)
  intro n _
  refine ⟨coeff (31*n) g, ?_, ?_⟩
  · rw [← PowerSeries.coeff_map, ← h, subst_power_coeff (by decide : 0 < 31)]
  · rw [← PowerSeries.coeff_map, hg, map_zero]

open Polynomial

theorem inert_kernel_product (f : S →+* K)
    (roots : Option (ZMod 31) → PowerSeries S)
    (A : PowerSeries S) (d : PowerSeries S)
    (hr : ∀ i, PowerSeries.map f (roots i) = PowerSeries.map f A)
    (j : ℕ) :
    PowerSeries.map f ((C d * ((∏ i, (X - C (roots i))) -
      (X - C A)^32)).coeff j) = 0 := by
  rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_sub,
    inert_map_prod31 (PowerSeries.map f) roots _ hr, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
    sub_self, mul_zero, coeff_zero]

theorem inert_kernel_eval (f : S →+* K) (a : ℕ → ℂ) (N : ℕ)
    (ha : ∀ n < N, a n ∈ inertKernel f) (x : S) :
    (∑ i ∈ Finset.range N, a i * S.subtype x ^ i) ∈ inertKernel f := by
  apply AddSubgroup.sum_mem
  intro i hi
  obtain ⟨z,hz,hf⟩ := ha i (Finset.mem_range.mp hi)
  exact ⟨z*x^i,by rw [map_mul,map_pow,hz],by rw [map_mul,hf,zero_mul]⟩

theorem inert_kernel_polynomial (f : S →+* K) (s : Finset ℕ) (b : ℕ → ℂ)
    (hb : ∀ i ∈ s, b i ∈ inertKernel f) :
    ∃ E : Polynomial S, E.map S.subtype = ∑ i ∈ s, C (b i)*X^i ∧ E.map f = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨E,hE,hf⟩ := ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    obtain ⟨z,hz,hz'⟩ := hb i (Finset.mem_insert_self _ _)
    refine ⟨C z * X^i + E, ?_, ?_⟩
    · rw [Finset.sum_insert hi, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, hz, hE]
    · rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hz', map_zero, zero_mul,
        hf, add_zero]

end Q494.Modular
