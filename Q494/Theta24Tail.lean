import Q494.EtaEulerHolomorphic
import Q494.ModularPrincipalRemovable

namespace Q494.Eta
open Filter Topology
noncomputable section

private def partialEuler19 (m n : ℕ) (q : ℂ) :=
  ∏ i ∈ Finset.range n, (1 - q ^ (m * (i+1)))

private theorem partialEuler19_bound {m : ℕ} (hm : 0 < m) {q : ℂ}
    (hq : ‖q‖ ≤ 1/4) (n : ℕ) :
    ‖partialEuler19 m n q‖ ≤ (2 : ℝ)^n := by
  induction n with
  | zero => simp [partialEuler19]
  | succ n ih =>
    have he : ‖q‖ ^ (m*(n+1)) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (by linarith)
    unfold partialEuler19 at *
    rw [Finset.prod_range_succ, norm_mul, pow_succ]
    apply mul_le_mul ih _ (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
    linarith

private theorem partialEuler19_error {m : ℕ} (hm : 0 < m) {q : ℂ}
    (hq : ‖q‖ ≤ 1/4) (n : ℕ) (hn : 19 ≤ n) :
    ‖partialEuler19 m n q - partialEuler19 m 19 q‖ + 2 * (2 * ‖q‖)^(n+1) ≤
      2 * (2 * ‖q‖)^20 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have he : n+1 ≤ m*(n+1) := by
      simpa using Nat.mul_le_mul_right (n+1) hm
    have hstep : ‖partialEuler19 m (n+1) q - partialEuler19 m n q‖ ≤
        (2 * ‖q‖)^(n+1) := by
      have hi : partialEuler19 m (n+1) q - partialEuler19 m n q =
          -(partialEuler19 m n q * q^(m*(n+1))) := by
        unfold partialEuler19
        rw [Finset.prod_range_succ]
        ring
      rw [hi, norm_neg, norm_mul, norm_pow, mul_pow]
      exact mul_le_mul ((partialEuler19_bound hm hq n).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ n)))
        (pow_le_pow_of_le_one (norm_nonneg _) (by linarith) he)
        (by positivity) (by positivity)
    have hd := norm_sub_le (partialEuler19 m (n+1) q - partialEuler19 m n q)
      (partialEuler19 m 19 q - partialEuler19 m n q)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (partialEuler19 m 19 q)] at hd
    have hw := mul_le_mul_of_nonneg_left hq
      (by positivity : 0 ≤ (2 * ‖q‖)^(n+1))
    rw [pow_succ (2 * ‖q‖) (n+1)]
    linarith

private theorem etaEuler_error19 {m : ℕ} (hm : 0 < m) {q : ℂ}
    (hq : ‖q‖ ≤ 1/4) :
    ‖etaEuler q m - partialEuler19 m 19 q‖ ≤ 2 * (2 * ‖q‖)^20 := by
  apply le_of_tendsto ((tendsto_etaEuler (q := q) (by linarith) hm).sub
    (tendsto_const_nhds (x := partialEuler19 m 19 q))).norm
  filter_upwards [eventually_ge_atTop 19] with n hn
  exact le_trans (b := ‖partialEuler19 m n q - partialEuler19 m 19 q‖ +
    2 * (2 * ‖q‖)^(n+1)) (le_add_of_nonneg_right (by positivity))
    (partialEuler19_error hm hq n hn)

theorem etaEuler_tail19 {m : ℕ} (hm : 0 < m) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ q in 𝓝 (0 : ℂ),
      etaEuler q m = (∏ i ∈ Finset.range 19, (1 - q ^ (m * (i+1)))) + q^19 * g q := by
  let r : ℂ → ℂ := fun q => (etaEuler q m - partialEuler19 m 19 q) / q^19
  have hsmall : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖q‖ ≤ 1/4 :=
    ((continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1/4))).mono fun _ h => h.le).filter_mono
        nhdsWithin_le_nhds
  have hd : ∀ᶠ q in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ r q := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with q hq hz
    have hp : DifferentiableAt ℂ (partialEuler19 m 19) q := by
      unfold partialEuler19
      fun_prop
    exact ((etaEuler_analyticAt (q := q) (by linarith) hm).differentiableAt.sub hp).div
      (differentiableAt_id.pow 19) (pow_ne_zero _ (show q ≠ 0 from hz))
  have hb : Asymptotics.IsBigO (𝓝[≠] (0 : ℂ)) r (fun _ => (1 : ℂ)) := by
    refine Asymptotics.IsBigO.of_bound (2 * 2^20) ?_
    filter_upwards [hsmall, self_mem_nhdsWithin] with q hq hz
    dsimp only [r]
    rw [norm_one, mul_one, norm_div, norm_pow,
      div_le_iff₀ (pow_pos (norm_pos_iff.mpr (show q ≠ 0 from hz)) _)]
    apply (etaEuler_error19 hm hq).trans
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) (by linarith) (by decide : 19 ≤ 20))
      (by positivity)
  obtain ⟨g, hg, he⟩ := Q494.principal_removable hd hb
  refine ⟨g, hg, ?_⟩
  have he' := eventually_nhdsWithin_iff.mp he
  filter_upwards [he'] with q hq
  change etaEuler q m = partialEuler19 m 19 q + _
  by_cases hz : q = 0
  · subst q
    have hh := etaEuler_error19 hm (q := 0) (by norm_num)
    simp only [norm_zero, mul_zero, zero_pow (by decide : 20 ≠ 0)] at hh
    simpa using sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  rw [← hq hz]
  dsimp only [r]
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hz)]
  ring

end
end Q494.Eta
