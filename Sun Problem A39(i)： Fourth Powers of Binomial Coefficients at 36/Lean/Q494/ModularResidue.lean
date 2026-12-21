import Q494.ModularAtPower

namespace Q494.Modular
open PowerSeries

variable {p : ℕ}

noncomputable def residueSeries (h : PowerSeries ℤ) (r : Fin p) : PowerSeries ℤ :=
  PowerSeries.mk fun k => coeff (r.val + p*k) h

private theorem residue_coeff (hp : 0 < p) (h : PowerSeries ℤ) (r : Fin p)
    (w : ℂ) (n : ℕ) :
    coeff n (traceAtPowerHom hp (residueSeries h r) * (C w * X)^r.val) =
      if r.val ≤ n then
        (if p ∣ n - r.val then
          ((coeff (r.val + p*((n-r.val)/p)) h : ℤ) : ℂ) else 0) * w^r.val
      else 0 := by
  rw [mul_pow, ← map_pow, ← mul_assoc, mul_comm _ (X^r.val), coeff_X_pow_mul']
  by_cases hr : r.val ≤ n
  · rw [if_pos hr, if_pos hr, mul_comm _ (C _), coeff_C_mul, mul_comm,
      traceAtPowerHom_apply, traceAtPower, coeff_mk]
    simp only [residueSeries, coeff_mk]
  · simp [hr]

theorem residue_rotation {ζ : ℂ} (hp : 0 < p) (hz : IsPrimitiveRoot ζ p)
    (h : PowerSeries ℤ) (j : ℕ) :
    (∑ r : Fin p, traceAtPowerHom hp (residueSeries h r) * (C (ζ^j) * X)^r.val) =
      PowerSeries.mk (fun n => ((coeff n h : ℤ) : ℂ) * (ζ^j)^n) := by
  ext n
  rw [map_sum, coeff_mk, Finset.sum_eq_single (⟨n%p, Nat.mod_lt n hp⟩ : Fin p)]
  · rw [residue_coeff]
    dsimp only
    have hn : n - n%p = p*(n/p) := by
      have := Nat.mod_add_div n p
      omega
    have hw : (ζ^j)^n = (ζ^j)^(n%p) := by
      calc
        _ = (ζ^j)^(n%p + p*(n/p)) := by rw [Nat.mod_add_div]
        _ = _ := by
          have he : (ζ^j)^p = 1 := by
            rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
          rw [pow_add, pow_mul, he, one_pow, mul_one]
    rw [if_pos (Nat.mod_le n p), hn, if_pos (dvd_mul_right p _),
      Nat.mul_div_cancel_left _ hp, Nat.mod_add_div, hw]
  · intro r _ hr
    rw [residue_coeff]
    by_cases hle : r.val ≤ n
    · have hd : ¬ p ∣ n - r.val := by
        rintro ⟨k,hk⟩
        apply hr
        apply Fin.ext
        change r.val = n%p
        have hn : n = r.val + p*k := by omega
        rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
      simp [hle, hd]
    · simp [hle]
  · simp

end Q494.Modular
