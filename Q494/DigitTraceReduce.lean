import Q494.CuspReduce

namespace Q494
open PowerSeries

theorem digit_trace_reduce (p : ℕ) (hp : 0 < p) (a : ℕ → ℂ)
    (b u v w : PowerSeries ℤ) (hb : constantCoeff b = 1)
    (h : (∑ i ∈ Finset.range p,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) b)^i) =
      PowerSeries.map (Int.castRingHom ℂ)
        (b^(p-1) * (u*v + (p : PowerSeries ℤ)^3 * X^p * u * w)))
    (B F : PowerSeries (ZMod (p^2)))
    (hB : PowerSeries.map (Int.castRingHom (ZMod (p^2))) b = B)
    (hu : PowerSeries.map (Int.castRingHom (ZMod (p^2))) u = B * subst (X*B) F)
    (hv : PowerSeries.map (Int.castRingHom (ZMod (p^2))) v *
      subst (X^p) (B * subst (X*B) F) = 1) :
    ∃ c : ℕ → ℤ, (∀ n < p, (c n : ℂ) = a n) ∧
      ∃ P : PowerSeries (ZMod (p^2)), (∀ n < p, coeff n P = (c n : ZMod (p^2))) ∧
      (∀ n, p ≤ n → coeff n P = 0) ∧
      subst (X*B) P * subst (X^p) (B * subst (X*B) F) =
        subst (X*B) F * B^p := by
  obtain ⟨c,ha,hc⟩ := Modular.trace_integral_prefix p a b u v w hb h
  let f := Int.castRingHom (ZMod (p^2))
  have hf := cusp_finite_poly p (fun i => f (c i)) B
  refine ⟨c, ha, _, ?_, hf.1, ?_⟩
  · intro n hn
    rw [map_sum, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
    · rw [coeff_C_mul]
      simp [coeff_X_pow, f]
    · intro i _ hi
      rw [coeff_C_mul]
      simp [coeff_X_pow, hi, hi.symm]
  rw [hf.2]
  have he := congrArg (PowerSeries.map f) hc
  have hz : (p : PowerSeries (ZMod (p^2)))^3 = 0 := by
    rw [show (p : PowerSeries (ZMod (p^2)))^3 = (p : PowerSeries (ZMod (p^2)))^2 * p by ring, digit_series_sq, zero_mul]
  change PowerSeries.map f b = B at hB
  change PowerSeries.map f u = _ at hu
  change PowerSeries.map f v * _ = 1 at hv
  simp only [map_sum, map_mul, map_pow, map_add, map_natCast, PowerSeries.map_X,
    PowerSeries.map_C, hB, hu, hz, zero_mul, add_zero] at he
  rw [he, mul_assoc, mul_assoc _ (PowerSeries.map f v), hv, mul_one,
    ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, mul_comm]

end Q494



