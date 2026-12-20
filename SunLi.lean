import RequestProject.PNT

namespace Sun

theorem invlog_deriv {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun u : ℝ => 1 / Real.log u) (-(1 / (t * Real.log t ^ 2))) t := by
  have ht₀ : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  simp only [one_div]
  rw [show -(t * Real.log t ^ 2)⁻¹ = -t⁻¹ / Real.log t ^ 2 by
    rw [mul_inv_rev, div_eq_mul_inv, neg_mul, mul_comm]]
  exact (Real.hasDerivAt_log ht₀.ne').inv hlog.ne'

theorem li2_deriv {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt Erdos768.li2 (1 / Real.log t) t := by
  have hc : ∀ u ∈ Set.Ioi (1 : ℝ), ContinuousAt (fun s : ℝ => 1 / Real.log s) u := by
    intro u hu
    have hu' : 1 < u := hu
    exact continuousAt_const.div (Real.continuousAt_log (by linarith : u ≠ 0))
      (Real.log_pos hu').ne'
  have ht' : t ∈ Set.Ioi (1 : ℝ) := show 1 < t by linarith
  have hseg : ContinuousOn (fun s : ℝ => 1 / Real.log s) (Set.Icc 2 t) := by
    intro u hu
    exact (hc u (show 1 < u by linarith [hu.1])).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc ht hseg)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc t ht') (hc t ht')

private theorem mvt_step {x n : ℝ} (hx : 2 ≤ x) (hn : 0 < n)
    (f f' : ℝ → ℝ) (hd : ∀ t : ℝ, 2 ≤ t → HasDerivAt f (f' t) t) :
    ∃ c ∈ Set.Ioo x (x + n), f' c * n = f (x + n) - f x := by
  have hab : x < x + n := by linarith
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun u hu => (hd u (hx.trans hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => hd u (hx.trans hu.1.le))
  rw [add_sub_cancel_left] at heq
  exact ⟨c, hc, (eq_div_iff hn.ne').mp heq⟩

private theorem li_kernel_antitone {a b n : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    n ^ 2 / (b * Real.log b ^ 2) ≤ n ^ 2 / (a * Real.log a ^ 2) := by
  have ha₀ : 0 < a := by linarith
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  apply div_le_div_of_nonneg_left (sq_nonneg n) (mul_pos ha₀ (pow_pos hlog 2))
  exact mul_le_mul hab (pow_le_pow_left₀ hlog.le (Real.log_le_log ha₀ hab) 2)
    (sq_nonneg _) (ha₀.le.trans hab)

theorem li2_bounds {x n : ℝ} (hx : 2 ≤ x) (hn : 0 < n) :
    n^2 / ((x + 2*n) * Real.log (x + 2*n)^2) ≤
      2 * Erdos768.li2 (x+n) - Erdos768.li2 x - Erdos768.li2 (x+2*n) ∧
    2 * Erdos768.li2 (x+n) - Erdos768.li2 x - Erdos768.li2 (x+2*n) ≤
      n^2 / (x * Real.log x^2) := by
  obtain ⟨u, hu, h₁⟩ := mvt_step hx hn
    (fun t => Erdos768.li2 (t+n) - Erdos768.li2 t)
    (fun t => 1 / Real.log (t+n) - 1 / Real.log t)
    (fun t ht => (HasDerivAt.comp_add_const t n
      (li2_deriv (by linarith : 2 ≤ t+n))).sub (li2_deriv ht))
  have hu₂ := hx.trans hu.1.le
  obtain ⟨v, hv, h₂⟩ := mvt_step hu₂ hn (fun t => 1 / Real.log t)
    (fun t => -(1 / (t * Real.log t ^ 2))) (fun _ ht => invlog_deriv ht)
  change (1 / Real.log (u+n) - 1 / Real.log u) * n =
    (Erdos768.li2 (x+n+n) - Erdos768.li2 (x+n)) -
      (Erdos768.li2 (x+n) - Erdos768.li2 x) at h₁
  change -(1 / (v * Real.log v ^ 2)) * n = 1 / Real.log (u+n) - 1 / Real.log u at h₂
  rw [show x+n+n = x+2*n by ring] at h₁
  have heq : 2 * Erdos768.li2 (x+n) - Erdos768.li2 x - Erdos768.li2 (x+2*n) =
      n^2 / (v * Real.log v ^ 2) := by
    calc
      _ = -((1 / Real.log (u+n) - 1 / Real.log u) * n) := by rw [h₁]; ring
      _ = _ := by rw [← h₂]; ring
  rw [heq]
  exact ⟨li_kernel_antitone (hu₂.trans hv.1.le) (by linarith [hu.2, hv.2]),
    li_kernel_antitone hx (hu.1.le.trans hv.1.le)⟩

end Sun
