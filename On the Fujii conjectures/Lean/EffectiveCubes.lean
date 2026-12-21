import CountingRace
import CubeCount
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

open Real Set MeasureTheory
namespace FujiiPaper
noncomputable section

private theorem gamma_fractional_mean {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Gamma (1+v) ≤ 1 := by
  have h := convexOn_Gamma.2 (x := 1) (y := 2) (by norm_num) (by norm_num)
    (sub_nonneg.mpr hv') hv (show 1-v+v=1 by ring)
  simp only [smul_eq_mul,mul_one,Gamma_one,Gamma_two] at h
  rwa [show 1-v+v*2 = 1+v by ring,show 1-v+v = 1 by ring] at h

/-- Counting the negative cubes by residue classes and retaining ten positive
primes gives the signed lower bound on the cubic scale. -/
theorem sharp_race_cube_scale_lower (kernel : MellinFamily) {b Y : ℝ}
    (hb : 30 ≤ b) (hy : 100 ≤ Y) :
    9.69 - (2*Y/15+2) < race kernel b 1 Y := by
  have hb0 : 0 < b := by linarith
  have hy0 : 0 < Y := by linarith
  let μ := volume.restrict (Ioi (0:ℝ))
  let n := fun u : ℝ => ⌊Y*u^b⁻¹⌋₊
  let F := fun (m : ℕ) (u : ℝ) => (modFourCount m (n u) : ℝ)*exp (-u)
  have hp : Integrable (F 1) μ := modFourCount_weight_integrable hb0 hy0 1 5 (by decide)
  have hn : Integrable (F 3) μ := modFourCount_weight_integrable hb0 hy0 3 3 (by decide)
  let q := (89/Y)^b
  have hq : 0 < q := rpow_pos_of_pos (by positivity) _
  let G := (Ici q).indicator (fun u : ℝ => 10*exp (-u))
  have gv : (∫ u, G u ∂μ) = 10*exp (-q) := by
    dsimp only [G,μ]
    rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (show Ici q ⊆ Ioi 0 from fun _ h => hq.trans_le h),
      integral_const_mul,integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]
  have gl : (∫ u, G u ∂μ) ≤ ∫ u, F 1 u ∂μ := by
    apply integral_mono_ae (Integrable.of_integral_ne_zero (gv.trans_ne (by positivity))) hp
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    dsimp only [G,F]
    by_cases h : u ∈ Ici q
    · rw [indicator_of_mem h]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      have hh : 89 ≤ n u := (Nat.le_floor_iff (mul_nonneg hy0.le (rpow_pos_of_pos hu _).le)).mpr (by
        push_cast
        rw [mul_comm Y,← div_le_iff₀ hy0,le_rpow_inv_iff_of_pos (by positivity) hu.le hb0]
        exact h)
      have hten : modFourCount 1 89 = 10 := by decide +kernel
      have hmono : modFourCount 1 89 ≤ modFourCount 1 (n u) := Nat.count_monotone _ (Nat.succ_le_succ hh)
      rw [hten] at hmono
      exact_mod_cast hmono
    · rw [indicator_of_notMem h]; positivity
  have v : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have mg : (∫ u, exp (-u)*u^b⁻¹ ∂μ) = Gamma (1+b⁻¹) := by
    rw [Gamma_eq_integral (by positivity : 0 < 1+b⁻¹)]
    simp [μ]
  have mi := Integrable.of_integral_ne_zero (mg.trans_ne (Gamma_pos_of_pos (by positivity)).ne')
  have me : (∫ u, exp (-u) ∂μ) = 1 := integral_exp_neg_Ioi_zero
  have ei : Integrable (fun u : ℝ => exp (-u)) μ := integrableOn_exp_neg_Ioi _
  have upper := integral_mono_ae hn (((mi.const_mul (2*Y/15)).add (ei.const_mul 2))) (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have h3 : (15:ℝ)*(modFourCount 3 (n u) : ℝ) ≤ 2*(n u:ℝ)+30 := by
      dsimp [modFourCount]; rw [Nat.count_eq_card_filter_range]
      exact_mod_cast three_mod_four_prime_count (n u)
    have hfloor : (n u:ℝ) ≤ Y*u^b⁻¹ := Nat.floor_le (mul_nonneg hy0.le (rpow_pos_of_pos hu _).le)
    have hcnt : (modFourCount 3 (n u) : ℝ) ≤ 2*Y/15*u^b⁻¹+2 := by linarith
    change (modFourCount 3 (n u) : ℝ)*exp (-u) ≤ _
    convert mul_le_mul_of_nonneg_right hcnt (exp_pos (-u)).le using 1 <;> dsimp <;> ring)
  change (∫ u, F 3 u ∂μ) ≤ ∫ u, (2*Y/15)*(exp (-u)*u^b⁻¹) + 2*exp (-u) ∂μ at upper
  rw [integral_add (mi.const_mul _) (ei.const_mul _),integral_const_mul,integral_const_mul,mg,me] at upper
  have hgam := mul_le_mul_of_nonneg_left (gamma_fractional_mean (inv_nonneg.mpr hb0.le) v)
    (by positivity : 0 ≤ 2*Y/15)
  have hq' : q ≤ (89/100:ℝ)^(30:ℕ) := by
    apply (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 89)
      (by norm_num : (0:ℝ)<100) hy) hb0.le).trans
    simpa using rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<89/100) (by norm_num) hb
  rw [gv] at gl
  have hq'' : q < 0.031 := hq'.trans_lt (by norm_num)
  have eqv : race kernel b 1 Y = (∫ u, F 1 u ∂μ)-(∫ u, F 3 u ∂μ) := by
    rw [race_eq_count_integral kernel hb0 hy0,← integral_sub hp hn]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _; dsimp [F,n]; ring
  rw [eqv]
  linarith [add_one_le_exp (-q)]

/-- Contribution from subtracting the signed prime cubes in the effective
endpoint formula, including the factor 1/3 from the prime-power sum. -/
theorem sharp_cube_contribution_upper {a X : ℝ} (ha : 10 ≤ a) (hx : 1000000 ≤ X)
    (kernel : MellinFamily) :
    ((∑' p : {p : ℕ // p.Prime ∧ p%4 = 3}, exp (-((((p.val:ℝ)^3)/X)^a))) -
     (∑' p : {p : ℕ // p.Prime ∧ p%4 = 1}, exp (-((((p.val:ℝ)^3)/X)^a)))) / 3 <
      2/45*X^(1/3:ℝ)+(2-9.69)/3 := by
  have hx0 : 0 < X := by linarith
  let Y := X^(1/3:ℝ)
  have hc {t : ℝ} (ht : 0 ≤ t) : (t^3)^(1/3:ℝ) = t := by
    rw [← rpow_natCast t 3,← rpow_mul ht]
    norm_num
  have hy : 100 ≤ Y := by
    have h := rpow_le_rpow (by norm_num : (0:ℝ) ≤ 100^3)
      (by norm_num; exact hx : (100:ℝ)^3 ≤ X) (by norm_num : (0:ℝ) ≤ 1/3)
    rwa [hc (by norm_num)] at h
  have hy3 : Y^3 = X := by
    dsimp [Y]; rw [← rpow_natCast _ 3,← rpow_mul hx0.le]; norm_num
  have eqk (m : ℕ) (p : {p : ℕ // p.Prime ∧ p%4=m}) :
      kernel.K (3*a) 1 (p.val/Y) = exp (-((((p.val:ℝ)^3)/X)^a)) := by
    have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.1.pos
    rw [first_order_kernel_eq kernel (by linarith : 0 < 3*a) (div_pos hp (by linarith : 0<Y))]
    dsimp only
    rw [rpow_mul (div_nonneg hp.le (by linarith : 0≤Y)),rpow_ofNat,div_pow,hy3]
  have lower := sharp_race_cube_scale_lower kernel (b := 3*a) (by linarith) hy
  unfold race at lower
  simp_rw [eqk] at lower
  dsimp only [Y] at lower
  linarith

end
end FujiiPaper
