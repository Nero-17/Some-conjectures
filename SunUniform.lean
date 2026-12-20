import SunPowerError
import SunLi

open Filter Set

namespace Sun

private theorem log_sixth_ratio_mono {y X : ℝ} (hy : 0 < y)
    (hlog : 6 ≤ Real.log y) (hyX : y ≤ X) :
    y / Real.log y ^ 6 ≤ X / Real.log X ^ 6 := by
  have hX := hy.trans_le hyX
  have hlogs := Real.log_le_log hy hyX
  have hly : 0 < Real.log y := by linarith
  have hlX := hly.trans_le hlogs
  have hratio : Real.log X / Real.log y ≤
      Real.exp ((Real.log X - Real.log y) / 6) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hly]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlogs) (sub_nonneg.mpr hlog)]
  have hpow : Real.log X ^ 6 / Real.log y ^ 6 ≤ X / y := by
    calc
      _ = (Real.log X / Real.log y) ^ 6 := (div_pow _ _ _).symm
      _ ≤ Real.exp ((Real.log X - Real.log y) / 6) ^ 6 :=
        pow_le_pow_left₀ (div_pos hlX hly).le hratio 6
      _ = Real.exp (Real.log X - Real.log y) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
        <;> ring
      _ = X / y := by rw [Real.exp_sub, Real.exp_log hX, Real.exp_log hy]
  rw [div_le_div_iff₀ (pow_pos hly 6) hy] at hpow
  rw [div_le_div_iff₀ (pow_pos hly 6) (pow_pos hlX 6), mul_comm y]
  exact hpow

theorem pi_li2_uniform : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ y : ℝ, 2 ≤ y → y ≤ X →
    |(Nat.primeCounting ⌊y⌋₊ : ℝ) - Erdos768.li2 y| ≤ C * (X / Real.log X ^ 6) := by
  obtain ⟨C, hC, hbound⟩ := pi_li2_power
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hbound.and ((eventually_ge_atTop (2 : ℝ)).and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 6))))
  obtain ⟨_, hT2, hlogT⟩ := hT T le_rfl
  have hTpos : 0 < T := by linarith
  have hlogpos : 0 < Real.log T := by linarith
  have hscale : 0 < T / Real.log T ^ 6 := div_pos hTpos (pow_pos hlogpos 6)
  have hcont : ContinuousOn (fun y : ℝ => |Erdos768.li2 y|) (Icc 2 T) := by
    intro y hy
    exact (li2_deriv hy.1).continuousAt.abs.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
  obtain ⟨A, hA⟩ := ((Set.finite_Iic ⌊T⌋₊).image
    (fun n : ℕ => (Nat.primeCounting n : ℝ))).bddAbove
  refine ⟨max C ((A + B) / (T / Real.log T ^ 6)), hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop T] with X hX
  intro y hy hyX
  rcases le_total T y with hTy | hyT
  · have hmono := log_sixth_ratio_mono (hTpos.trans_le hTy) (hT y hTy).2.2 hyX
    have hpos := hscale.trans_le (log_sixth_ratio_mono hTpos hlogT hX)
    exact (hT y hTy).1.trans ((mul_le_mul_of_nonneg_left hmono hC.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le))
  · have hpi : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ A :=
      hA ⟨⌊y⌋₊, Nat.floor_mono hyT, rfl⟩
    have hli : |Erdos768.li2 y| ≤ B := hB ⟨y, ⟨hy, hyT⟩, rfl⟩
    have hmono := log_sixth_ratio_mono hTpos hlogT hX
    calc
      _ ≤ |(Nat.primeCounting ⌊y⌋₊ : ℝ)| + |Erdos768.li2 y| := abs_sub _ _
      _ ≤ A + B := add_le_add (by rwa [abs_of_nonneg (Nat.cast_nonneg _)]) hli
      _ ≤ max C ((A + B) / (T / Real.log T ^ 6)) * (T / Real.log T ^ 6) :=
        (div_le_iff₀ hscale).mp (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (hC.le.trans (le_max_left _ _))

end Sun
