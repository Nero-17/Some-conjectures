import CountingRace

open Real Set MeasureTheory
namespace FujiiPaper
noncomputable section

private theorem first_gap_width {X a : ℝ} (hX : 0 < X) (hu : X ≤ 600)
    (ha : 10 ≤ a) (ha' : a ≤ 45) :
    1 / (2 * (120:ℝ)^45) ≤ (5/X)^a - (3/X)^a := by
  have hbase : (1/120:ℝ) ≤ 5/X := (le_div_iff₀ hX).mpr (by linarith)
  have hlow : (1/120:ℝ)^45 ≤ (5/X)^a := by
    calc
      _ = (1/120:ℝ)^(45:ℝ) := by norm_num
      _ ≤ (1/120:ℝ)^a := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ha'
      _ ≤ _ := rpow_le_rpow (by norm_num) hbase (by linarith)
  have hrel : (3/5:ℝ)^a ≤ 1/2 := by
    apply (rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 3/5) (by norm_num) ha).trans
    norm_num
  have he : (3/X)^a = (3/5:ℝ)^a*(5/X)^a := by
    rw [← mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  rw [he]
  have h := mul_le_mul_of_nonneg_right hrel (rpow_nonneg (by positivity : 0 ≤ 5/X) a)
  linarith

private theorem cutoff_1200 {a X u : ℝ} (ha : 10 ≤ a) (hX : 0 < X) (hX' : X ≤ 600)
    (hu : 0 ≤ u) (hu' : u ≤ 1024) : X*u^a⁻¹ ≤ 1200 := by
  have ha' : 0 < a := by linarith
  have hpow : u^a⁻¹ ≤ 2 := by
    have ht : u ≤ (2:ℝ)^a := hu'.trans (by
      apply le_trans _ (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha)
      norm_num)
    have hh := rpow_le_rpow hu ht (inv_nonneg.mpr ha'.le)
    rwa [← rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_inv_cancel₀ ha'.ne',rpow_one] at hh
  linarith [mul_le_mul hX' hpow (rpow_nonneg hu _) (by norm_num : (0:ℝ) ≤ 600)]

private def countIntegrand (a X u : ℝ) :=
  ((modFourLead ⌊X*u^a⁻¹⌋₊ : ℤ) : ℝ)*exp (-u)

private theorem middle_pointwise {a X u : ℝ} (ha : 10 ≤ a) (hX : 5 ≤ X) (hX' : X ≤ 600)
    (hu : 0 < u) : countIntegrand a X u ≤
      (Ioi (1024:ℝ)).indicator (fun z => 1202 * exp ((-1/2)*z)) u -
      (Ico ((3/X)^a) ((5/X)^a)).indicator (fun _ => exp (-1)) u := by
  have ha' : 0 < a := by linarith
  have hx : 0 < X := by linarith
  let t := X*u^a⁻¹
  have ht : 0 ≤ t := mul_nonneg hx.le (rpow_pos_of_pos hu _).le
  have test (p : ℕ) : ((p:ℝ)/X)^a ≤ u ↔ p ≤ ⌊t⌋₊ := by
    rw [Nat.le_floor_iff ht,← le_rpow_inv_iff_of_pos (div_nonneg (Nat.cast_nonneg _) hx.le) hu.le ha',
      div_le_iff₀ hx]
    dsimp [t]; rw [mul_comm]
  have up : (5/X)^a ≤ 1 := rpow_le_one (by positivity) ((div_le_one hx).mpr hX) ha'.le
  change (modFourLead ⌊t⌋₊ : ℝ)*exp (-u) ≤ _
  by_cases small : u ≤ 1024
  · rw [indicator_of_notMem (show u ∉ Ioi (1024:ℝ) from not_lt.mpr small)]
    by_cases gap : u ∈ Ico ((3/X)^a) ((5/X)^a)
    · have hn := modFourLead_first_gap ((test 3).mp (by exact_mod_cast gap.1))
          (lt_of_not_ge (fun h => gap.2.not_ge (by simpa using (test 5).mpr h)))
      rw [hn,indicator_of_mem gap]
      push_cast
      linarith [exp_le_exp.mpr (neg_le_neg (gap.2.le.trans up))]
    · rw [indicator_of_notMem gap,sub_zero]
      have hfloor := (Nat.floor_le ht).trans (cutoff_1200 ha hx hX' hu.le small)
      have hlead := modFourLead_nonpositive_to_1200 (n := ⌊t⌋₊) (by exact_mod_cast hfloor)
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hlead) (exp_pos _).le
  · have hu' : 1024 < u := lt_of_not_ge small
    rw [indicator_of_mem (show u ∈ Ioi (1024:ℝ) from hu'),
      indicator_of_notMem (show u ∉ Ico ((3/X)^a) ((5/X)^a) from fun h => by linarith [h.2]),sub_zero]
    have hinv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hpow := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ u) hinv
    rw [rpow_one] at hpow
    have tbound : t ≤ 600*u := mul_le_mul hX' hpow (rpow_nonneg hu.le _) (by norm_num)
    have hc : (modFourLead ⌊t⌋₊ : ℝ) ≤ 600*u+1 := by
      have h1 := Nat.count_le (p := fun p => p.Prime ∧ p % 4 = 1) (n := ⌊t⌋₊+1)
      have h2 : (modFourCount 1 ⌊t⌋₊ : ℝ) ≤ ⌊t⌋₊ + (1:ℝ) := by exact_mod_cast h1
      simp only [modFourLead,Int.cast_sub,Int.cast_natCast]
      linarith [Nat.floor_le ht,Nat.cast_nonneg (α := ℝ) (modFourCount 3 ⌊t⌋₊)]
    have hh := add_one_le_exp (u/2)
    have hmul : (modFourLead ⌊t⌋₊ : ℝ) ≤ 1202*exp (u/2) := by linarith [exp_pos (u/2)]
    apply (mul_le_mul_of_nonneg_right hmul (exp_pos _).le).trans_eq
    rw [mul_assoc,← exp_add]; congr 2; ring

/-- The positive interval from 3 to 5 dominates the tail beyond 1200
throughout the first middle-scale window of the endpoint proof. -/
theorem first_order_middle_scale_negative (kernel : MellinFamily) {a X : ℝ}
    (ha : 10 ≤ a) (ha' : a ≤ 45) (hX : 5 ≤ X) (hu : X ≤ 600) :
    race kernel a 1 X < 0 := by
  have hx : 0 < X := by linarith
  have ha0 : 0 < a := by linarith
  let μ := volume.restrict (Ioi (0:ℝ))
  let gap := Ico ((3/X)^a) ((5/X)^a)
  let tail := Ioi (1024:ℝ)
  have gs : gap ⊆ Ioi (0:ℝ) := fun _ h => (rpow_pos_of_pos (by positivity : 0 < 3/X) _).trans_le h.1
  have ts : tail ⊆ Ioi (0:ℝ) := fun _ h => (by norm_num : (0:ℝ) < 1024).trans h
  have gb := first_gap_width hx hu ha ha'
  have gw : (3/X)^a ≤ (5/X)^a := by linarith [show (0:ℝ) ≤ 1/(2*120^45) by positivity]
  let T := tail.indicator (fun u : ℝ => 1202*exp ((-1/2)*u))
  let G := gap.indicator (fun _ => exp (-1))
  have tailVal : (∫ u, T u ∂μ) = 2404*exp (-512) := by
    dsimp only [μ,T]
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr ts,integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0)]
    norm_num
    ring
  have gapVal : (∫ u, G u ∂μ) = ((5/X)^a-(3/X)^a)*exp (-1) := by
    dsimp only [μ,G]
    rw [integral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr gs,setIntegral_const]
    simp [gap,measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr gw),smul_eq_mul]
  have ti : Integrable T μ := Integrable.of_integral_ne_zero (tailVal.trans_ne (by positivity))
  have gi : Integrable G μ := Integrable.of_integral_ne_zero (gapVal.trans_ne
    (mul_pos ((by positivity : 0 < (1:ℝ)/(2*120^45)).trans_le gb) (exp_pos _)).ne')
  have fi : Integrable (countIntegrand a X) μ := by
    have f := (modFourCount_weight_integrable ha0 hx 1 5 (by decide)).sub
      (modFourCount_weight_integrable ha0 hx 3 3 (by decide))
    apply f.congr
    exact ae_of_all _ fun u => by simp [countIntegrand,modFourLead,sub_mul]
  have bound := integral_mono_ae fi (ti.sub gi) ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono
    fun u h => middle_pointwise ha hX hu h)
  have eqv : race kernel a 1 X = ∫ u, countIntegrand a X u ∂μ := by
    simpa only [countIntegrand,modFourLead,Int.cast_sub,Int.cast_natCast,μ] using race_eq_count_integral kernel ha0 hx
  rw [eqv]
  apply bound.trans_lt
  change (∫ u, T u - G u ∂μ) < 0
  rw [integral_sub ti gi,tailVal,gapVal,sub_neg]
  have ec : (2404:ℝ)*(2*120^45) < exp 511 := by
    have e := Real.add_one_le_exp (1:ℝ)
    have hle : (2:ℝ)^511 ≤ exp 1 ^ (511:ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h := Real.exp_nat_mul 1 511
    norm_num only [Nat.cast_ofNat,mul_one] at h
    rw [← h] at hle
    have arith : (2404:ℕ)*(2*120^45) < 2^511 := by decide +kernel
    exact (show (2404:ℝ)*(2*120^45) < 2^511 by exact_mod_cast arith).trans_le hle
  have numeric : 2404*exp (-512) < (1/(2*120^45))*exp (-1) := by
    rw [exp_neg,exp_neg,show (512:ℝ) = 511+1 by norm_num,exp_add]
    field_simp
    nlinarith [mul_pos (sub_pos.mpr ec) (exp_pos 1)]
  exact numeric.trans_le (mul_le_mul_of_nonneg_right gb (exp_pos _).le)

theorem first_order_negative_to_600 (kernel : MellinFamily) {a X : ℝ}
    (ha : 10 ≤ a) (ha' : a ≤ 45) (hX : 0 < X) (hu : X ≤ 600) :
    race kernel a 1 X < 0 := by
  by_cases hx : X ≤ 29
  · exact (first_order_small_scale_margin kernel ha hX hx).trans (by
      have := exp_pos (-((19/X)^a)); linarith)
  · exact first_order_middle_scale_negative kernel ha ha' (by linarith) hu

end
end FujiiPaper
