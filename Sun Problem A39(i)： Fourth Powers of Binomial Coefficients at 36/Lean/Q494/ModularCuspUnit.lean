import Q494.ModularAtPower
import Q494.ModularRegularJoin

namespace Q494.Modular

open PowerSeries

theorem inverse_cusp_unit (u : PowerSeries ℤ) (hu : constantCoeff u = 1) :
    ∃ a : PowerSeries ℤ, u * (1 + X * a) = 1 := by
  have hs : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)
  have hinv : ∃ v : PowerSeries ℤ, u * v = 1 := by
    obtain ⟨w,hw⟩ := hs
    exact ⟨↑(w⁻¹), by rw [← hw]; exact w.mul_inv⟩
  obtain ⟨v,hv⟩ := hinv
  have h0 := congrArg constantCoeff hv
  rw [map_mul, hu, one_mul, map_one] at h0
  have hd : X^1 ∣ v - 1 := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    have en : n = 0 := by omega
    rw [en, coeff_zero_eq_constantCoeff_apply, map_sub, h0, map_one, sub_self]
  obtain ⟨a,ha⟩ := hd
  rw [pow_one] at ha
  exact ⟨a, by rw [← ha, show 1 + (v - 1) = v by ring, hv]⟩

theorem inverse_cusp_at_power {p : ℕ} (hp : 0 < p)
    (u : PowerSeries ℤ) (hu : constantCoeff u = 1) :
    ∃ a : PowerSeries ℤ, u * (1 + X*a) = 1 ∧
      traceAtPowerHom hp u * (1 + X^p * traceAtPowerHom hp a) = 1 := by
  obtain ⟨a,h⟩ := inverse_cusp_unit u hu
  refine ⟨a,h,?_⟩
  have he := congrArg (traceAtPowerHom hp) h
  simp only [map_mul, map_add, map_one, traceAtPowerHom_X] at he
  exact he

end Q494.Modular


namespace Q494.Modular
open Polynomial

theorem cusp_product_integral {p : ℕ} {ζ : ℂ} (hp : 1 < p)
    (hz : IsPrimitiveRoot ζ p) (a u v : PowerSeries ℤ)
    (P : Polynomial (PowerSeries ℤ))
    (h : (∏ i ∈ Finset.range p, (1 - C (regularRotation p ζ a i) * X)) =
      P.map (traceAtPowerHom (Nat.zero_lt_of_lt hp)))
    (k : ℕ) (hk : 2 ≤ k) :
    let f := traceAtPowerHom (Nat.zero_lt_of_lt hp)
    ∃ y : PowerSeries ℤ, ((C (f (PowerSeries.X^(p-1))) - C (f (u*v)) * X) *
      (∏ i ∈ Finset.range p, (1 - C (f ((p : PowerSeries ℤ)^2*u) *
          regularRotation p ζ a i) * X))).coeff k = f ((p : PowerSeries ℤ)^2 * y) := by
  exact regular_high_coefficients hp hz a u v (traceAtPowerHom (Nat.zero_lt_of_lt hp))
    (traceAtPowerHom_injective _) (traceAtPowerHom_X _) (traceAtPowerHom_apply _ _) P h k hk

end Q494.Modular
