import Mathlib

open Complex ModularGroup EisensteinSeries
open scoped Real

namespace Q494.Eta

theorem e2_fricke (u : UpperHalfPlane) :
    (π * I / 12) * E2 (S • u) / (u : ℂ)^2 =
      (π * I / 12) * E2 u + 1 / (2 * (u : ℂ)) := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : (π * I / 12) * (1 / (2 * riemannZeta 2)) * (-2 * π * I) =
      (1 : ℂ) / 2 := by
    rw [riemannZeta_two]
    field_simp
    <;> ring_nf
    <;> simp [Complex.I_sq]
  simp only [E2, Pi.smul_apply, smul_eq_mul]
  rw [G2_S_transform u]
  calc
    _ = (π * I / 12) * (1 / (2 * riemannZeta 2) *
          (((u : ℂ)^2)⁻¹ * G2 (S • u) - -2 * π * I / (u : ℂ))) +
          (π * I / 12) * (1 / (2 * riemannZeta 2)) * (-2 * π * I) / (u : ℂ) := by ring
    _ = _ := by rw [hc]; ring

end Q494.Eta
