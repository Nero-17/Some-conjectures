import Q494.ModularRegular
import Q494.CuspSubst

namespace Q494.Modular

open PowerSeries

variable {p : ℕ}

private theorem powerZero (hp : 0 < p) :
    PowerSeries.constantCoeff ((X : PowerSeries ℂ)^p) = 0 := by
  rw [map_pow, constantCoeff_X, zero_pow hp.ne']

noncomputable def traceAtPowerHom (hp : 0 < p) :
    PowerSeries ℤ →+* PowerSeries ℂ :=
  (cuspSubst (X^p) (powerZero hp)).comp (PowerSeries.map (Int.castRingHom ℂ))

theorem traceAtPowerHom_X (hp : 0 < p) : traceAtPowerHom hp X = X^p := by
  rw [traceAtPowerHom, RingHom.comp_apply, PowerSeries.map_X, cuspSubst_X]

theorem traceAtPowerHom_apply (hp : 0 < p) (a : PowerSeries ℤ) :
    traceAtPowerHom hp a = traceAtPower p a := by
  have hb : HasSubst ((X : PowerSeries ℂ)^p) :=
    HasSubst.of_constantCoeff_zero (powerZero hp)
  ext n
  rw [traceAtPowerHom, RingHom.comp_apply, cuspSubst_apply, coeff_subst' hb,
    traceAtPower, coeff_mk]
  have hc (z : ℤ) : Int.castRingHom ℂ z = (z : ℂ) := rfl
  simp only [smul_eq_mul, coeff_map, hc, ← pow_mul]
  trans ∑ i ∈ ({n / p} : Finset ℕ), ((coeff i a : ℤ) : ℂ) * coeff n (X^(p*i) : PowerSeries ℂ)
  · apply finsum_eq_sum_of_support_subset
    intro i hi
    change i ∈ ({n / p} : Finset ℕ)
    simp only [Finset.mem_singleton]
    by_contra hne
    have hn : n ≠ p*i := by
      rintro rfl
      exact hne (Nat.mul_div_cancel_left i hp).symm
    change ((coeff i a : ℤ) : ℂ) * coeff n (X^(p*i) : PowerSeries ℂ) ≠ 0 at hi
    exact hi (by simp [coeff_X_pow, hn, Ne.symm hn])
  · rw [Finset.sum_singleton]
    by_cases h : p ∣ n
    · rw [if_pos h, Nat.mul_div_cancel' h]
      simp [coeff_X_pow]
    · have hn : n ≠ p*(n/p) := fun e => h ⟨_, e⟩
      simp [h, coeff_X_pow, hn, Ne.symm hn]

theorem traceAtPowerHom_injective (hp : 0 < p) :
    Function.Injective (traceAtPowerHom hp) := by
  intro a b h
  rw [traceAtPowerHom_apply, traceAtPowerHom_apply] at h
  ext n
  have he := congrArg (coeff (p*n)) h
  simpa [traceAtPower, coeff_mk, Nat.mul_div_cancel_left n hp] using he

theorem regularRotation_integral {ζ : ℂ} (hp : 1 < p)
    (hz : IsPrimitiveRoot ζ p) (a : PowerSeries ℤ) :
    traceAtPowerHom (Nat.zero_lt_of_lt hp) ((p : PowerSeries ℤ) * X * traceExtract p a) =
      ∑ j ∈ Finset.range p, regularRotation p ζ a j :=
  regularRotation_witness hp hz a (traceAtPowerHom (Nat.zero_lt_of_lt hp))
    (traceAtPowerHom_X (Nat.zero_lt_of_lt hp)) (traceAtPowerHom_apply (Nat.zero_lt_of_lt hp) _)

end Q494.Modular

