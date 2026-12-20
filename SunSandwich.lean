import SunDefs
import SunLi
import SunScale
import SunUniform

open Filter
namespace Sun

theorem minimum_sandwich : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (n : ℝ)^2 / (topX n * Real.log (topX n)^2) -
      C * (topX n / Real.log (topX n)^6) ≤ minimum n ∧
    minimum n ≤ (n : ℝ)^2 / ((pn n : ℝ) * Real.log (pn n : ℝ)^2) +
      C * (topX n / Real.log (topX n)^6) := by
  obtain ⟨C, hC, hu⟩ := pi_li2_uniform
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [topX_tendsto.eventually hu, eventually_gt_atTop (0 : ℕ)] with n h hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have bounds (p : ℕ) (hp : p ∈ allowed n) :
      (n : ℝ)^2 / (topX n * Real.log (topX n)^2) -
        4*C * (topX n / Real.log (topX n)^6) ≤ excess n p ∧
      excess n p ≤ (n : ℝ)^2 / ((p : ℝ) * Real.log (p : ℝ)^2) +
        4*C * (topX n / Real.log (topX n)^6) := by
    obtain ⟨hprime, hle⟩ := mem_allowed.mp hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have ht : (p : ℝ) + 2*n ≤ topX n := by
      unfold topX
      gcongr
    have err (k : ℕ) (hk : 2 ≤ (k : ℝ)) (hk' : (k : ℝ) ≤ topX n) :=
      abs_le.mp (h k hk hk')
    have e₀ := err p hp2 (by linarith)
    have e₁ := err (p+n) (by push_cast; linarith) (by push_cast; linarith)
    have e₂ := err (p+2*n) (by push_cast; linarith) (by push_cast; linarith)
    simp only [Nat.floor_natCast] at e₀ e₁ e₂
    push_cast at e₁ e₂
    obtain ⟨hl, hr⟩ := li2_bounds hp2 hn'
    have hlog : 0 < Real.log ((p : ℝ) + 2*n) := Real.log_pos (by linarith)
    have hd := div_le_div_of_nonneg_left (sq_nonneg (n : ℝ))
      (show 0 < ((p : ℝ) + 2*n) * Real.log ((p : ℝ) + 2*n)^2 by positivity)
      (mul_le_mul ht (pow_le_pow_left₀ hlog.le
        (Real.log_le_log (by positivity) ht) 2) (sq_nonneg _) (by linarith))
    unfold excess
    constructor
    · linarith only [hd, hl, e₀.2, e₁.1, e₂.2]
    · linarith only [hr, e₀.1, e₁.2, e₂.1]
  exact ⟨le_minimum (fun p hp => (bounds p hp).1),
    (minimum_le (pn_mem_allowed n)).trans (bounds _ (pn_mem_allowed n)).2⟩

end Sun

