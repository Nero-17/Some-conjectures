import Q494.EtaEulerHolomorphic
import Q494.SunEta

namespace Q494.Modular
open Filter Topology Function Q494.Eta UpperHalfPlane
noncomputable section

theorem coord71_h_product (τ : ℂ) :
    quotient ModularForm.eta hRow τ =
      (Periodic.qParam 1 τ)⁻¹ *
      (etaEuler (Periodic.qParam 1 τ) 1 ^ 3 * etaEuler (Periodic.qParam 1 τ) 5 /
        (etaEuler (Periodic.qParam 1 τ) 2 * etaEuler (Periodic.qParam 1 τ) 10 ^ 3)) := by
  have hp : Periodic.qParam 24 τ ^ 3 * Periodic.qParam 24 (5*τ) /
      (Periodic.qParam 24 (2*τ) * Periodic.qParam 24 (10*τ)^3) =
      (Periodic.qParam 1 τ)⁻¹ := by
    unfold Periodic.qParam
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have h1 := eta_multiple τ 1
  have h2 := eta_multiple τ 2
  have h5 := eta_multiple τ 5
  have h10 := eta_multiple τ 10
  norm_num only [Nat.cast_one, Nat.cast_ofNat, one_mul] at h1 h2 h5 h10
  rw [h_formula, h1, h2, h5, h10, ← hp]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
  ac_rfl

theorem coord71_h_principal :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 1 ∧
      ∀ z : ℂ, Periodic.qParam 1 z * quotient ModularForm.eta hRow z =
        H (Periodic.qParam 1 z) := by
  have hz (m : ℕ) (hm : 0 < m) : etaEuler 0 m = 1 := by
    have h (i : ℕ) : (1 : ℂ) - 0 ^ (m * (i+1)) = 1 := by
      rw [zero_pow (by positivity : m * (i+1) ≠ 0), sub_zero]
    simp [etaEuler, h]
  refine ⟨fun q => etaEuler q 1 ^ 3 * etaEuler q 5 /
      (etaEuler q 2 * etaEuler q 10 ^ 3), ?_, ?_, ?_⟩
  · exact (((etaEuler_analyticAt_zero (m := 1) (by decide)).pow 3).mul
      (etaEuler_analyticAt_zero (m := 5) (by decide))).div
      ((etaEuler_analyticAt_zero (m := 2) (by decide)).mul
      ((etaEuler_analyticAt_zero (m := 10) (by decide)).pow 3))
      (by simp [hz 2 (by decide), hz 10 (by decide)])
  · simp [hz 1 (by decide), hz 2 (by decide), hz 5 (by decide), hz 10 (by decide)]
  · intro z
    rw [coord71_h_product, mul_inv_cancel_left₀ (show Periodic.qParam 1 z ≠ 0 from
      Complex.exp_ne_zero _)]

end
end Q494.Modular
