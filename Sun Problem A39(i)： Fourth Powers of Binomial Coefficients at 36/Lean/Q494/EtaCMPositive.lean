import Q494.EtaJoin

namespace Q494.Eta

open Complex Function Filter Topology

private theorem q_imaginary (y h : ℝ) :
    Periodic.qParam h (y * I) = (Real.exp (-(2 * Real.pi * y) / h) : ℂ) := by
  rw [Periodic.qParam, Complex.ofReal_exp]
  push_cast
  congr 1
  rw [show 2 * (Real.pi : ℂ) * I * (y * I) =
    2 * Real.pi * y * (I * I) by ring, Complex.I_mul_I]
  ring

theorem eta_imaginary_positive (y : ℝ) (hy : 0 < y) :
    ∃ a : ℝ, 0 < a ∧ ModularForm.eta (y * I) = (a : ℂ) := by
  have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
  have hq : ‖Periodic.qParam 1 (y * I)‖ < 1 := by
    rw [q_imaginary, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_lt_one_iff]
    have := Real.pi_pos
    simpa using (neg_neg_of_pos (show 0 < 2 * Real.pi * y by positivity))
  let f : ℕ → ℂ := fun n => 1 - ModularForm.eta_q n (y * I)
  have hf : ∀ n, f n = (‖f n‖ : ℂ) := by
    intro n
    let r := Real.exp (-(2 * Real.pi * y) / 1)
    have hr : r < 1 := by
      rw [q_imaginary, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hq
      exact hq
    have hp : 0 < 1 - r ^ (n+1) :=
      sub_pos.mpr (pow_lt_one₀ (Real.exp_pos _).le hr (Nat.succ_ne_zero n))
    have he : f n = ((1 - r^(n+1) : ℝ) : ℂ) := by
      unfold f ModularForm.eta_q
      rw [q_imaginary]
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have ht : (∏' n, f n) = (‖∏' n, f n‖ : ℂ) := by
    by_cases hm : Multipliable f
    case neg => simp [tprod_eq_one_of_not_multipliable hm]
    have hl : Tendsto (fun s : Finset ℕ => ∏ n ∈ s, f n) atTop (𝓝 (∏' n, f n)) :=
      hm.hasProd
    apply tendsto_nhds_unique hl
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp hl.norm).congr'
    filter_upwards [] with s
    change (‖∏ n ∈ s, f n‖ : ℂ) = ∏ n ∈ s, f n
    rw [norm_prod, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun n _ => (hf n).symm
  have hn : (∏' n, f n) ≠ 0 := ModularForm.eta_tprod_ne_zero (z := y * I) hz
  refine ⟨Real.exp (-(2 * Real.pi * y) / 24) * ‖∏' n, f n‖,
    mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hn), ?_⟩
  change Periodic.qParam 24 (y * I) * (∏' n, f n) = _
  rw [q_imaginary, Complex.ofReal_mul, ← ht]

theorem u_imaginary_positive (y : ℝ) (hy : 0 < y) :
    ∃ a : ℝ, 0 < a ∧ quotient ModularForm.eta uRow (y * I) = (a : ℂ) := by
  obtain ⟨a, ha, ea⟩ := eta_imaginary_positive y hy
  obtain ⟨b, hb, eb⟩ := eta_imaginary_positive (2*y) (by positivity)
  obtain ⟨c, hc, ec⟩ := eta_imaginary_positive (5*y) (by positivity)
  obtain ⟨d, hd, ed⟩ := eta_imaginary_positive (10*y) (by positivity)
  refine ⟨(a*b/(c*d))^2, by positivity, ?_⟩
  push_cast at eb ec ed ⊢
  rw [u_formula, ← mul_assoc (2 : ℂ), ← mul_assoc (5 : ℂ), ← mul_assoc (10 : ℂ),
    ea, eb, ec, ed]

end Q494.Eta
