import Q494.EtaJoin

namespace Q494.Eta
open Function
noncomputable section

def etaEuler (q : ℂ) (m : ℕ) : ℂ :=
  ∏' i : ℕ, (1 - q ^ (m * (i+1)))

theorem qParam_multiple (τ : ℂ) (m : ℕ) :
    Periodic.qParam 1 (m*τ) = Periodic.qParam 1 τ ^ m := by
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem eta_multiple (τ : ℂ) (m : ℕ) :
    ModularForm.eta (m*τ) = Periodic.qParam 24 (m*τ) *
      etaEuler (Periodic.qParam 1 τ) m := by
  unfold ModularForm.eta etaEuler
  congr 1
  apply tprod_congr
  intro i
  unfold ModularForm.eta_q
  rw [qParam_multiple, pow_mul]

theorem prefactor (τ : ℂ) :
    (Periodic.qParam 24 τ * Periodic.qParam 24 (2*τ) /
      (Periodic.qParam 24 (5*τ) * Periodic.qParam 24 (10*τ)))^2 =
        (Periodic.qParam 1 τ)⁻¹ := by
  unfold Periodic.qParam
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub,
    ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem eta_u_product (τ : ℂ) :
    quotient ModularForm.eta uRow τ =
      (Periodic.qParam 1 τ)⁻¹ *
      (etaEuler (Periodic.qParam 1 τ) 1 * etaEuler (Periodic.qParam 1 τ) 2 /
        (etaEuler (Periodic.qParam 1 τ) 5 * etaEuler (Periodic.qParam 1 τ) 10))^2 := by
  have h1 := eta_multiple τ 1
  have h2 := eta_multiple τ 2
  have h5 := eta_multiple τ 5
  have h10 := eta_multiple τ 10
  norm_num only [Nat.cast_one, Nat.cast_ofNat, one_mul] at h1 h2 h5 h10
  rw [u_formula, h1, h2, h5, h10, ← prefactor τ]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
  ac_rfl

theorem qX_cross_product (q a b : ℂ) (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    q * (q⁻¹ * (a/b)^2 + 6 + 25 / (q⁻¹ * (a/b)^2)) * (a^2*b^2) =
      (a^2)^2 + 6*q*(a^2*b^2) + 25*q^2*(b^2)^2 := by
  field_simp <;> ring

theorem qX_cross_of_eta (τ : ℂ) (hu : quotient ModularForm.eta uRow τ ≠ 0) :
    let q := Periodic.qParam 1 τ
    let a := etaEuler q 1 * etaEuler q 2
    let b := etaEuler q 5 * etaEuler q 10
    let u := quotient ModularForm.eta uRow τ
    q * (u + 6 + 25/u) * (a^2*b^2) =
      (a^2)^2 + 6*q*(a^2*b^2) + 25*q^2*(b^2)^2 := by
  let q := Periodic.qParam 1 τ
  let a := etaEuler q 1 * etaEuler q 2
  let b := etaEuler q 5 * etaEuler q 10
  have he : quotient ModularForm.eta uRow τ = q⁻¹ * (a/b)^2 := eta_u_product τ
  rw [he] at hu
  have hq : q ≠ 0 := by intro h; simp [h] at hu
  have ha : a ≠ 0 := by intro h; simp [h] at hu
  have hb : b ≠ 0 := by intro h; simp [h] at hu
  dsimp only
  rw [he]
  exact qX_cross_product q a b hq ha hb

end
end Q494.Eta
