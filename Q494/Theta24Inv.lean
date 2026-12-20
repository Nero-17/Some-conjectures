import Q494.Theta24Delta
import Q494.ModularPrincipalGroup
import Q494.SunOrderCore
import Q494.SunLaws

namespace Q494.Modular
open UpperHalfPlane
open scoped Manifold

noncomputable def theta24Ratio (z : ℂ) := sunTheta sunU z ^ 24 / theta24Delta z

theorem theta24Ratio_diff {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ theta24Ratio z := by
  have he (m : ℕ) (h : 0 < m) :
      ModularForm.eta ((m : ℂ)*z) ≠ 0 ∧
      DifferentiableAt ℂ (fun w => ModularForm.eta ((m : ℂ)*w)) z := by
    have hm : 0 < ((m : ℂ)*z).im := by
      simpa using mul_pos (show (0 : ℝ) < m by exact_mod_cast h) hz
    exact ⟨ModularForm.eta_ne_zero hm,
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hm).comp z
        ((hasDerivAt_id' z).differentiableAt.const_mul (m : ℂ))⟩
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  have h5 := he 5 (by decide)
  have h10 := he 10 (by decide)
  norm_num at h1 h2 h5 h10
  exact ((sunTheta_analytic hz).differentiableAt.pow 24).div
    ((((h1.2.mul h2.2).mul h5.2).mul h10.2).pow 24)
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h1.1 h2.1) h5.1) h10.1))

private theorem ratio_transform (W : IntMat) (z : ℂ) (hz : 0 < z.im)
    (hd : 0 < W.det) (χ : ℤ) (hs : (χ : ℂ)^24 = 1)
    (ht : slashTwo (sunTheta sunU) W z = (χ : ℂ)*sunTheta sunU z)
    (he : theta24Delta (fracAct W z) =
      (rowValue W 1 z ^ 2 / (W.det : ℂ))^24 * theta24Delta z) :
    theta24Ratio (fracAct W z) = theta24Ratio z := by
  have hn := (positive_action W z hd hz).1
  have hm : (W.det : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hne : rowValue W 1 z ^ 2 / (W.det : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hn) hm
  have ht' : sunTheta sunU (fracAct W z) =
      (rowValue W 1 z ^ 2 / (W.det : ℂ)) * ((χ : ℂ) * sunTheta sunU z) := by
    rw [← ht, slashTwo]
    field_simp
  unfold theta24Ratio
  rw [ht', mul_pow, mul_pow, hs, one_mul, he, mul_div_mul_left _ _ (pow_ne_zero _ hne)]

theorem theta24Ratio_two (z : ℂ) (hz : 0 < z.im) :
    theta24Ratio (fracAct sunTwo z) = theta24Ratio z := by
  have hd : sunTwo.det = 2 := by norm_num [sunTwo, Matrix.det_fin_two]
  have hp : 0 < sunTwo.det := by rw [hd]; decide
  apply ratio_transform sunTwo z hz hp 1 (by norm_num)
    (sunU_action _ _ hp hz 1 (.inl ⟨rfl, sunU_two⟩)).2.1
  simpa only [hd, Int.cast_ofNat] using theta24Delta_two z hz

theorem theta24Ratio_ten (z : ℂ) (hz : 0 < z.im) :
    theta24Ratio (fracAct sunTen z) = theta24Ratio z := by
  have hd : sunTen.det = 10 := by norm_num [sunTen, Matrix.det_fin_two]
  have hp : 0 < sunTen.det := by rw [hd]; decide
  apply ratio_transform sunTen z hz hp (-1) (by norm_num)
    (sunU_action _ _ hp hz (-1) (.inr ⟨rfl, sunU_ten⟩)).2.1
  simpa only [hd, Int.cast_ofNat] using theta24Delta_ten z hz

theorem theta24Ratio_five (z : ℂ) (hz : 0 < z.im) :
    theta24Ratio (fracAct sunFive z) = theta24Ratio z := by
  have hd := positive_action sunTen z (by norm_num [sunTen,Matrix.det_fin_two]) hz
  have hrow (i : Fin 2) : rowValue (sunTwo * sunTen) i z = 2 * rowValue sunFive i z := by
    fin_cases i <;> norm_num [sunTwo,sunTen,sunFive,rowValue,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have e : fracAct (sunTwo * sunTen) z = fracAct sunFive z := by
    unfold fracAct
    rw [hrow,hrow,mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]
  rw [← e,fracAct_mul sunTwo sunTen z hd.1,theta24Ratio_two _ hd.2,theta24Ratio_ten _ hz]

variable {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}

theorem theta24Ratio_gamma (h : Eta.RouseWebb ModularForm.eta ord)
    (M : IntMat) (hm : InW10 1 M) (z : ℂ) (hz : 0 < z.im) :
    theta24Ratio (fracAct M z) = theta24Ratio z := by
  have hp : 0 < M.det := by rw [hm.1]; decide
  apply ratio_transform M z hz hp 1 (by norm_num)
    (sunU_action _ _ hp hz 1 (.inl ⟨rfl, sunU_level h M hm⟩)).2.1
  rw [theta24Delta_gamma M hm.1 hm.2.2.2 z hz, hm.1, Int.cast_one, div_one, ← pow_mul]

theorem theta24Ratio_mem (h : Eta.RouseWebb ModularForm.eta ord) :
    (fun z : ℍ => theta24Ratio (z : ℂ)) ∈ modularPlus principalGroup := by
  apply principal_group_mem theta24Ratio
  · intro z
    exact (theta24Ratio_diff (z := (z : ℂ)) z.im_pos).mdifferentiableAt.comp
      z (UpperHalfPlane.mdifferentiable_coe z)
  intro d χ hl W hw z hz
  have step (hd : d ∣ 10) (hp : 0 < d) (B : IntMat) (hb : InW10 d B)
      (hi : theta24Ratio (fracAct B z) = theta24Ratio z) :
      theta24Ratio (fracAct W z) = theta24Ratio z := by
    obtain ⟨U,hu,hc,e⟩ := inW10_left_quotient hd hp.ne' hw hb
    have hB := positive_action B z (by rw [hb.1]; exact hp) hz
    rw [e, fracAct_mul U B z hB.1,
      theta24Ratio_gamma h U ⟨hu,one_dvd _,one_dvd _,hc⟩ _ hB.2, hi]
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact theta24Ratio_gamma h W hw z hz
  · exact step (by decide) (by decide) sunTwo
      (by norm_num [InW10,sunTwo,Matrix.det_fin_two]) (theta24Ratio_two z hz)
  · exact step (by decide) (by decide) sunTen
      (by norm_num [InW10,sunTen,Matrix.det_fin_two]) (theta24Ratio_ten z hz)
  · exact step (by decide) (by decide) sunFive
      (by norm_num [InW10,sunFive,Matrix.det_fin_two]) (theta24Ratio_five z hz)

end Q494.Modular
