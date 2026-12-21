import Q494.EtaEulerAnalytic

namespace Q494.Eta
open Filter Topology
noncomputable section

private def partialEuler (m n : ℕ) (q : ℂ) :=
  ∏ i ∈ Finset.range n, (1 - q ^ (m * (i+1)))

private theorem partialEuler_bound {m : ℕ} (hm : 0 < m) {q : ℂ}
    (hq : ‖q‖ ≤ 1/4) (n : ℕ) :
    ‖partialEuler m n q‖ ≤ (2 : ℝ)^n := by
  induction n with
  | zero => simp [partialEuler]
  | succ n ih =>
    have he : ‖q‖ ^ (m*(n+1)) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (by linarith)
    unfold partialEuler at *
    rw [Finset.prod_range_succ, norm_mul, pow_succ]
    apply mul_le_mul ih _ (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
    linarith

private theorem partialEuler_error {m : ℕ} (hm : 0 < m) {q : ℂ}
    (hq : ‖q‖ ≤ 1/4) (n : ℕ) (hn : 13 ≤ n) :
    ‖partialEuler m n q - partialEuler m 13 q‖ + 2 * (2 * ‖q‖)^(n+1) ≤
      2 * (2 * ‖q‖)^14 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have he : n+1 ≤ m*(n+1) := by
      simpa using Nat.mul_le_mul_right (n+1) hm
    have hstep : ‖partialEuler m (n+1) q - partialEuler m n q‖ ≤
        (2 * ‖q‖)^(n+1) := by
      have hi : partialEuler m (n+1) q - partialEuler m n q =
          -(partialEuler m n q * q^(m*(n+1))) := by
        unfold partialEuler
        rw [Finset.prod_range_succ]
        ring
      rw [hi, norm_neg, norm_mul, norm_pow, mul_pow]
      exact mul_le_mul ((partialEuler_bound hm hq n).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ n)))
        (pow_le_pow_of_le_one (norm_nonneg _) (by linarith) he)
        (by positivity) (by positivity)
    have hd := norm_sub_le (partialEuler m (n+1) q - partialEuler m n q)
      (partialEuler m 13 q - partialEuler m n q)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (partialEuler m 13 q)] at hd
    have hw := mul_le_mul_of_nonneg_left hq
      (by positivity : 0 ≤ (2 * ‖q‖)^(n+1))
    rw [pow_succ (2 * ‖q‖) (n+1)]
    linarith

private theorem etaEuler_error {m : ℕ} (hm : 0 < m) {q : ℂ}
    (hq : ‖q‖ ≤ 1/4) :
    ‖etaEuler q m - partialEuler m 13 q‖ ≤ 2 * (2 * ‖q‖)^14 := by
  apply le_of_tendsto ((tendsto_etaEuler (q := q) (by linarith) hm).sub
    (tendsto_const_nhds (x := partialEuler m 13 q))).norm
  filter_upwards [eventually_ge_atTop 13] with n hn
  exact le_trans (b := ‖partialEuler m n q - partialEuler m 13 q‖ +
    2 * (2 * ‖q‖)^(n+1)) (le_add_of_nonneg_right (by positivity))
    (partialEuler_error hm hq n hn)

theorem etaEuler_tail {m : ℕ} (hm : 0 < m) :
    ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧ ∀ᶠ q in 𝓝 (0 : ℂ),
      etaEuler q m = (∏ i ∈ Finset.range 12, (1 - q ^ (m * (i+1)))) + q^13 * g q := by
  let r : ℂ → ℂ := fun q => (etaEuler q m - partialEuler m 13 q) / q^13
  have hsmall : ∀ᶠ q in 𝓝 (0 : ℂ), ‖q‖ ≤ 1/4 :=
    (continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1/4))).mono fun _ h => h.le
  have hr : ContinuousAt r 0 := by
    have h0 : r 0 = 0 := by simp [r]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hu : Tendsto (fun q : ℂ => (2 * 2^14 : ℝ) * ‖q‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const.mul continuous_norm :
        Continuous (fun q : ℂ => (2 * 2^14 : ℝ) * ‖q‖)).tendsto 0
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
    filter_upwards [hsmall] with q hq
    by_cases hz : q = 0
    · simp [hz, h0]
    dsimp only [r]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) _)]
    exact (etaEuler_error hm hq).trans (le_of_eq (by ring))
  refine ⟨fun q => r q - partialEuler m 12 q * q^(m*13-13), ?_, ?_⟩
  · apply hr.sub
    unfold partialEuler
    fun_prop
  filter_upwards [hsmall] with q hq
  have he : q^13 * r q = etaEuler q m - partialEuler m 13 q := by
    by_cases hz : q = 0
    · subst q
      have hh := etaEuler_error hm (q := 0) (by norm_num)
      simp only [norm_zero, mul_zero, zero_pow (by decide : 14 ≠ 0)] at hh
      rw [norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))]
      simp
    exact mul_div_cancel₀ _ (pow_ne_zero _ hz)
  have hd : q^13 * q^(m*13-13) = q^(m*13) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : 13 ≤ m*13)]
  have hs : partialEuler m 13 q = partialEuler m 12 q * (1 - q^(m*13)) :=
    Finset.prod_range_succ _ 12
  change etaEuler q m = partialEuler m 12 q + _
  rw [hs] at he
  linear_combination -he + partialEuler m 12 q * hd

theorem etaEuler_continuousAt_zero {m : ℕ} (hm : 0 < m) :
    ContinuousAt (fun q => etaEuler q m) 0 := by
  obtain ⟨g, hg, he⟩ := etaEuler_tail hm
  have hc : ContinuousAt (fun q : ℂ =>
      (∏ i ∈ Finset.range 12, (1 - q ^ (m * (i+1)))) + q^13 * g q) 0 := by
    fun_prop
  apply hc.congr
  filter_upwards [he] with q hq
  exact hq.symm

end
end Q494.Eta
