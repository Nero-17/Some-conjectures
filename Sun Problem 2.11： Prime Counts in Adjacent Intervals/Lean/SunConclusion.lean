import SunSandwich
import SunScale

open Filter Asymptotics
open scoped Topology

namespace Sun

private theorem nat_large_real : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))

private theorem scale_pos :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) / Real.log n ^ 3 := by
  filter_upwards [nat_large_real] with n hn
  exact div_pos (zero_lt_one.trans hn) (pow_pos (Real.log_pos hn) _)

private theorem main_ratio (y : ℕ → ℝ)
    (hy : y ~[atTop] (fun n : ℕ => (n : ℝ) * Real.log n))
    (hl : (fun n => Real.log (y n)) ~[atTop] (fun n : ℕ => Real.log n)) :
    Tendsto (fun n : ℕ => ((n : ℝ)^2 / (y n * Real.log (y n)^2)) /
      ((n : ℝ) / Real.log n ^ 3)) atTop (𝓝 1) := by
  apply (isEquivalent_iff_tendsto_one (scale_pos.mono fun _ h => h.ne')).mp
  have hn : (fun n : ℕ => (n : ℝ)^2) ~[atTop] (fun n : ℕ => (n : ℝ)^2) :=
    IsEquivalent.refl
  refine (hn.div (hy.mul (hl.pow 2))).congr_right ?_
  filter_upwards [nat_large_real] with n h
  have hp := zero_lt_one.trans h
  have hlp := Real.log_pos h
  change (n : ℝ)^2 / (n * Real.log n * Real.log n ^ 2) = n / Real.log n ^ 3
  field_simp
  <;> ring

private theorem error_ratio (C : ℝ) :
    Tendsto (fun n : ℕ => C * (topX n / Real.log (topX n)^6) /
      ((n : ℝ) / Real.log n ^ 3)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (topX n / Real.log (topX n)^6) /
      (n * Real.log n / Real.log n ^ 6)) atTop (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp
      (topX_asymptotic.div (log_topX_asymptotic.pow 6))
    filter_upwards [nat_large_real] with n hn
    have hp := zero_lt_one.trans hn
    have hl := Real.log_pos hn
    positivity
  have hlog : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have ht := ((tendsto_const_nhds (x := C)).mul h).mul (hlog.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [nat_large_real, topX_tendsto.eventually (eventually_gt_atTop (1 : ℝ))]
    with n hn hx
  have hp := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  have htpos := Real.log_pos hx
  field_simp
  <;> ring

theorem minimum_ratio :
    Tendsto (fun n : ℕ => minimum n / ((n : ℝ) / Real.log n ^ 3)) atTop (𝓝 1) := by
  obtain ⟨C, _, hb⟩ := minimum_sandwich
  have hlo := (main_ratio topX topX_asymptotic log_topX_asymptotic).sub (error_ratio C)
  have hhi := (main_ratio _ pn_asymptotic log_pn_asymptotic).add (error_ratio C)
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hb, scale_pos] with n hn hp
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hn.1 hp.le
  · filter_upwards [hb, scale_pos] with n hn hp
    rw [← add_div]
    exact div_le_div_of_nonneg_right hn.2 hp.le

theorem minimum_asymptotic :
    minimum ~[atTop] (fun n : ℕ => (n : ℝ) / Real.log n ^ 3) :=
  (isEquivalent_iff_tendsto_one (scale_pos.mono fun _ h => h.ne')).mpr minimum_ratio

theorem minimumInt_ratio :
    Tendsto (fun n : ℕ => (minimumInt n : ℝ) / ((n : ℝ) / Real.log n ^ 3))
      atTop (𝓝 1) := by
  simpa only [cast_minimumInt] using minimum_ratio

theorem eventually_excess_pos :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → p ≤ pn n → 0 < excess n p := by
  filter_upwards [scale_pos, minimum_ratio.eventually (lt_mem_nhds zero_lt_one)]
    with n hp h
  intro p hprime hle
  have hm : 0 < minimum n := by
    simpa only [zero_mul] using (lt_div_iff₀ hp).mp h
  exact hm.trans_le (minimum_le (mem_allowed.mpr ⟨hprime, hle⟩))

theorem eventually_no_progression :
    ∀ᶠ n : ℕ in atTop, ¬ ∃ p ∈ allowed n, Progression n p := by
  filter_upwards [eventually_excess_pos] with n hn
  rintro ⟨p, hp, h⟩
  obtain ⟨hprime, hle⟩ := mem_allowed.mp hp
  exact (hn p hprime hle).ne' h.excess_eq_zero

theorem sun_conjecture_false :
    ¬ ∀ n : ℕ, 1 < n → ∃ p ∈ allowed n, Progression n p := by
  intro h
  obtain ⟨n, hn, hno⟩ := ((eventually_gt_atTop (1 : ℕ)).and eventually_no_progression).exists
  exact hno (h n hn)

end Sun

