import FractionalDensity
import Mathlib.Probability.Distributions.Beta

open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace FujiiPaper
noncomputable section

private def betaWeight (p q u : ℝ) := u^(p-1)*(1-u)^(q-1)

private theorem betaWeight_integrable {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (betaWeight p q) (Ioo 0 1) := by
  have nn (u : ℝ) : 0 ≤ betaPDFReal p q u := by
    by_cases h : 0 < u ∧ u < 1
    · exact (betaPDFReal_pos h.1 h.2 hp hq).le
    · simp [betaPDFReal,h]
  have hi : Integrable (betaPDFReal p q) := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (measurable_betaPDFReal p q).aestronglyMeasurable (ae_of_all _ nn)).mp
    change (∫⁻ u, betaPDF p q u) ≠ ⊤
    simp [hp,hq]
  apply ((hi.const_mul (beta p q)).integrableOn).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
  rw [betaPDFReal, if_pos (show 0 < u ∧ u < 1 from hu), betaWeight]
  field_simp [(beta_pos hp hq).ne']

/-- Scaling the convolution interval to the unit interval separates the endpoint
power from a bounded, positive, continuous factor. -/
private def betaProfile (p q : ℝ) (A B : ℝ → ℝ) (x : ℝ) :=
  ∫ u in Ioo (0:ℝ) 1, betaWeight p q u * (A (x*u)*B (x*(1-u)))

private theorem betaProfile_regular {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (pa : ∀ x, 0 < A x) (pb : ∀ x, 0 < B x) {a b : ℝ}
    (ba : ∀ x, A x ≤ a) (bb : ∀ x, B x ≤ b) :
    Continuous (betaProfile p q A B) ∧ (∀ x, 0 < betaProfile p q A B x) ∧
      ∃ C, ∀ x, betaProfile p q A B x ≤ C := by
  let m := volume.restrict (Ioo (0:ℝ) 1)
  let F := fun x u : ℝ => betaWeight p q u * (A (x*u)*B (x*(1-u)))
  have hi : Integrable (fun u => betaWeight p q u * (a*b)) m :=
    (betaWeight_integrable hp hq).mul_const _
  have pw {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < betaWeight p q u :=
    mul_pos (rpow_pos_of_pos hu.1 _) (rpow_pos_of_pos (sub_pos.mpr hu.2) _)
  have hm (x) : AEStronglyMeasurable (F x) m := by
    dsimp [F,betaWeight]; fun_prop
  have bound (x) : ∀ᵐ u ∂m, ‖F x u‖ ≤ betaWeight p q u * (a*b) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    have pos := mul_pos (pw hu) (mul_pos (pa (x*u)) (pb (x*(1-u))))
    rw [Real.norm_of_nonneg pos.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ba _) (bb _) (pb _).le ((pa 0).le.trans (ba 0))) (pw hu).le
  have hiF x := hi.mono' (hm x) (bound x)
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun u => betaWeight p q u * (a*b))
    · exact Eventually.of_forall hm
    · exact Eventually.of_forall bound
    · exact hi
    · exact ae_of_all _ fun u => (show Continuous (fun x => F x u) by dsimp [F]; fun_prop).continuousAt
  constructor
  · intro x
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ (hiF x)).mpr
    · apply (Real.volume_Ioo (a := 0) (b := 1) ▸ (by norm_num : 0 < ENNReal.ofReal ((1:ℝ)-0))).trans_le (measure_mono ?_)
      intro u hu
      exact ⟨(mul_pos (pw hu) (mul_pos (pa _) (pb _))).ne',hu⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      exact (mul_pos (pw hu) (mul_pos (pa _) (pb _))).le
  · refine ⟨∫ u, betaWeight p q u * (a*b) ∂m, fun x => integral_mono_ae (hiF x) hi ?_⟩
    exact (bound x).mono fun u hu => (le_abs_self (F x u)).trans hu

private def weightedProfile (p s : ℝ) (A : ℝ → ℝ) (x : ℝ) :=
  x^(p-1) * exp (-(s*x)) * A x

private theorem scaled_profile_convolution (p q s : ℝ) (A B : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ t in 0..x, weightedProfile p s A t * weightedProfile q s B (x-t)) =
      weightedProfile (p+q) s (betaProfile p q A B) x := by
  let f := fun t => weightedProfile p s A t * weightedProfile q s B (x-t)
  have scale : (∫ t in 0..x, f t) = x * ∫ u in (0:ℝ)..1, f (x*u) := by
    rw [intervalIntegral.integral_comp_mul_left _ hx.ne', mul_zero, mul_one, smul_eq_mul]
    field_simp
  change (∫ t in 0..x, f t) = _
  rw [scale,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  simp only [weightedProfile,betaProfile]
  rw [← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only [f,weightedProfile,betaWeight]
  rw [show x-x*u = x*(1-u) by ring, mul_rpow hx.le hu.1.le, mul_rpow hx.le (sub_nonneg.mpr hu.2.le)]
  have ex : exp (-(s*(x*u))) * exp (-(s*(x*(1-u)))) = exp (-(s*x)) := by
    rw [← exp_add]; congr 1; ring
  have pw : x^(p+q-1) = x * (x^(p-1)*x^(q-1)) := by
    conv_lhs => rw [show p+q-1 = 1+((p-1)+(q-1)) by ring, rpow_add hx, rpow_add hx, rpow_one]
  rw [pw,← ex]
  ring

private theorem weighted_profile_transform (p q s : ℝ) (A B : ℝ → ℝ)
    (ha : IntegrableOn (weightedProfile p s A) (Ioi 0))
    (hb : IntegrableOn (weightedProfile q s B) (Ioi 0)) :
    (∫ x in Ioi (0:ℝ), weightedProfile (p+q) s (betaProfile p q A B) x) =
      (∫ x in Ioi (0:ℝ), weightedProfile p s A x) * ∫ x in Ioi (0:ℝ), weightedProfile q s B x := by
  have h := integral_posConvolution ha hb (ContinuousLinearMap.mul ℝ ℝ)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun x hx => (scaled_profile_convolution p q s A B hx).symm

private def rateProfile (r j x : ℝ) := exp (-(j*max x 0)) / Gamma r

private theorem rateProfile_transform {r j s : ℝ} (hr : 0 < r) (hs : 0 < s+j) :
    (∫ x in Ioi (0:ℝ), weightedProfile r s (rateProfile r j) x) = 1/(s+j)^r := by
  calc
    _ = ∫ x in Ioi (0:ℝ), (x^(r-1)*exp (-((s+j)*x)))/Gamma r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change 0 < x at hx
      simp only [weightedProfile,rateProfile,max_eq_left hx.le, add_mul,neg_add,exp_add]
      ring
    _ = _ := by
      rw [integral_div, integral_rpow_mul_exp_neg_mul_Ioi hr hs,div_rpow zero_le_one hs.le,one_rpow]
      field_simp [(Gamma_pos_of_pos hr).ne']

private theorem exists_ratio_profile {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ A : ℝ → ℝ, Continuous A ∧ (∀ x, 0 < A x) ∧ (∃ C, ∀ x, A x ≤ C) ∧
      ∀ s > 0, (∫ x in Ioi (0:ℝ), weightedProfile (((n:ℝ)+1)*r) s A x) =
        Gamma s ^ r / Gamma (s+((n:ℝ)+1))^r := by
  have rc (j : ℝ) : Continuous (rateProfile r j) := by unfold rateProfile; fun_prop
  have rp (j x : ℝ) : 0 < rateProfile r j x := div_pos (exp_pos _) (Gamma_pos_of_pos hr)
  have rb (j : ℝ) (hj : 0 ≤ j) (x : ℝ) : rateProfile r j x ≤ 1/Gamma r :=
    div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hj (le_max_right _ _))))
      (Gamma_pos_of_pos hr).le
  induction n with
  | zero =>
    refine ⟨_,rc 0,rp 0,⟨_,rb 0 le_rfl⟩,?_⟩
    intro s hs
    simp only [Nat.cast_zero,zero_add,one_mul]
    rw [rateProfile_transform hr (by simpa : 0 < s+0),add_zero,Gamma_add_one hs.ne',
      mul_rpow hs.le (Gamma_pos_of_pos hs).le]
    field_simp
  | succ n ih =>
    obtain ⟨A,ca,pa,⟨C,ba⟩,ha⟩ := ih
    let j : ℝ := (n:ℝ)+1
    have hj : 0 < j := by dsimp [j]; positivity
    obtain ⟨cc,pp,bb⟩ := betaProfile_regular (mul_pos hj hr) hr ca (rc j) pa (rp j) ba (rb j hj.le)
    refine ⟨_,cc,pp,bb,?_⟩
    intro s hs
    have he : ((n.succ:ℝ)+1)*r = j*r+r := by dsimp [j]; push_cast; ring
    have hj' : s+((n.succ:ℝ)+1) = (s+j)+1 := by dsimp [j]; push_cast; ring
    have hsj := add_pos hs hj
    have ia := Integrable.of_integral_ne_zero ((ha s hs).trans_ne (div_pos
      (rpow_pos_of_pos (Gamma_pos_of_pos hs) r) (rpow_pos_of_pos (Gamma_pos_of_pos hsj) r)).ne')
    have ib := Integrable.of_integral_ne_zero ((rateProfile_transform hr hsj).trans_ne
      (one_div_pos.mpr (rpow_pos_of_pos hsj r)).ne')
    rw [he,hj',weighted_profile_transform _ _ _ _ _ ia ib,rateProfile_transform hr hsj,
      show (∫ x in Ioi (0:ℝ), weightedProfile (j*r) s A x) = _ from ha s hs,
      Gamma_add_one hsj.ne', mul_rpow hsj.le (Gamma_pos_of_pos hsj).le]
    dsimp only [j]
    ring

theorem fractional_gamma_density_exists {r : ℝ} (hr : 0 < r) : ∃ f, HasGammaMoments r f := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1/r)
  let k : ℝ := (n:ℝ)+1
  have hk : 0 < k := by dsimp [k]; positivity
  let d := k*r-1
  have hd : 0 < d := by
    have := (div_lt_iff₀ hr).mp hn
    dsimp [d,k]; nlinarith
  obtain ⟨A,ca,pa,⟨C,ba⟩,ha⟩ := exists_ratio_profile hr n
  let h := fun x : ℝ => (max x 0)^d * exp (-x) * A x
  have hc : Continuous h := by
    apply Continuous.mul _ ca
    exact ((continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hd.le)).mul
      (continuous_exp.comp continuous_neg)
  have hbase (x : ℝ) (hx : 0 < x) : x^d * exp (-x) ≤ d^d := by
    have hl := Real.log_le_sub_one_of_pos (div_pos hx hd)
    rw [Real.log_div hx.ne' hd.ne'] at hl
    rw [rpow_def_of_pos hx, rpow_def_of_pos hd, ← exp_add, exp_le_exp]
    nlinarith [(mul_le_mul_of_nonneg_right hl hd.le), div_mul_cancel₀ x hd.ne']
  apply hasGammaMoments_of_ratio_kernel hr hk.le hc (fun x =>
    mul_nonneg (mul_nonneg (rpow_nonneg (le_max_right _ _) _) (exp_pos _).le) (pa _).le)
    (fun x hx => mul_pos (mul_pos (rpow_pos_of_pos (lt_max_of_lt_left hx) _) (exp_pos _)) (pa _))
    (B := d^d * C)
  · intro x
    dsimp only [h]
    by_cases hx : 0 < x
    · rw [max_eq_left hx.le]
      exact mul_le_mul (hbase _ hx) (ba _) (pa _).le (rpow_pos_of_pos hd _).le
    · rw [max_eq_right (le_of_not_gt hx),zero_rpow hd.ne',zero_mul,zero_mul]
      exact mul_nonneg (rpow_pos_of_pos hd _).le ((pa 0).le.trans (ba 0))
  · intro s hs
    rw [← ha s hs, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only [h]
      by_cases hx : 0 < x
      · rw [indicator_of_mem (show x ∈ Ioi 0 from hx),max_eq_left hx.le]
        dsimp only [weightedProfile,d,k]
        rw [show -(s*x) = -x + -((s-1)*x) by ring, exp_add]
        ring
      · simp [indicator_of_notMem (show x ∉ Ioi 0 from hx),max_eq_right (le_of_not_gt hx),zero_rpow hd.ne']

/-- The two-parameter family of the paper exists for all positive exponents and orders. -/
theorem mellinFamily_nonempty : Nonempty MellinFamily :=
  mellinFamily_nonempty_iff_fractional.mpr fun _ hr _ => fractional_gamma_density_exists hr

end
end FujiiPaper
