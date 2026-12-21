import Q494.DigitWProduct
import Q494.CuspExp
import Q494.DigitSeriesUnit

namespace Q494
open PowerSeries

theorem cusp_theta_tail (p : ℕ) [Fact p.Prime] (F : PowerSeries (ZMod (p^2)))
    (hf : constantCoeff F = 1)
    (hd : X^p ∣ digitTheta F) : X^p ∣ F - 1 := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro n hn
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff_apply, map_sub, hf, map_one, sub_self]
  | succ k =>
    have h := PowerSeries.X_pow_dvd_iff.mp hd (k+1) hn
    rw [digitTheta, coeff_succ_X_mul, coeff_derivative] at h
    have hcop : Nat.Coprime (k+1) (p^2) :=
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hn)).symm.pow_right 2
    have hu : IsUnit ((k+1 : ℕ) : ZMod (p^2)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    rw [map_sub, coeff_one, if_neg (Nat.succ_ne_zero _), sub_zero]
    apply hu.mul_right_cancel
    rw [zero_mul]
    simpa [mul_comm] using h

theorem cusp_exp_of_theta (p : ℕ) [Fact p.Prime]
    (V U : PowerSeries (ZMod (p^2))) (hv : constantCoeff V = 1)
    (hu : constantCoeff U = 0)
    (hd : X^p ∣ digitTheta V + V * digitTheta U) :
    ∃ M : PowerSeries (ZMod (p^2)),
      V^p = (∑ k ∈ Finset.range p,
        (-(p : PowerSeries (ZMod (p^2))) * U)^k *
          C ((k.factorial : ZMod (p^2))⁻¹)) + X^p * M := by
  have hs := digit_series_sq p
  have hvu : IsUnit V := isUnit_iff_constantCoeff.mpr (by rw [hv]; exact isUnit_one)
  have hd1 : digitTheta (1 + (p : PowerSeries (ZMod (p^2))) * U) =
      (p : PowerSeries (ZMod (p^2))) * digitTheta U := by
    have hc (n : ℕ) : digitTheta (n : PowerSeries (ZMod (p^2))) = 0 := by
      induction n with
      | zero => simp [digitTheta]
      | succ n ih =>
        rw [Nat.cast_succ]
        simpa [digitTheta] using ih
    have ha (a : PowerSeries (ZMod (p^2))) : digitTheta (1+a) = digitTheta a := by
      simp [digitTheta]
    rw [ha, digitTheta_mul, hc, zero_mul, zero_add]
  have htail : X^p ∣ digitTheta (V^p * (1 + (p : PowerSeries (ZMod (p^2))) * U)) := by
    obtain ⟨L,hL⟩ := hd
    obtain ⟨W,hW⟩ := (show V ∣ (p : PowerSeries (ZMod (p^2))) * V^p * L from hvu.dvd)
    refine ⟨W, ?_⟩
    apply hvu.mul_left_cancel
    rw [digitTheta_mul, hd1, mul_add, ← mul_assoc, digit_theta_power]
    linear_combination (p : PowerSeries (ZMod (p^2))) * V^p * hL +
      X^p * hW + V^p * digitTheta V * U * hs
  obtain ⟨L,hL⟩ := cusp_theta_tail p _ (by rw [map_mul, map_pow,hv,one_pow,
    map_add,map_one,map_mul,hu,mul_zero,add_zero,one_mul]) htail
  rw [cusp_exp_trunc (Fact.out : p.Prime)]
  refine ⟨L * (1 - (p : PowerSeries (ZMod (p^2))) * U), ?_⟩
  linear_combination (1 - (p : PowerSeries (ZMod (p^2))) * U) * hL + V^p * U^2 * hs

end Q494

