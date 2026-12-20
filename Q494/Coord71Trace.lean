import Q494.Eta50Analytic
import Q494.SunLaws

namespace Q494.Modular
open Q494.Eta Filter Topology UpperHalfPlane
noncomputable section

def coord71H := quotient ModularForm.eta hRow
def coord71F (c : ℂ) (z : ℂ) := coord71H z - sunU z + c * (sunU z / coord71H z)

theorem coord71_ne {z : ℂ} (hz : 0 < z.im) : coord71H z ≠ 0 :=
  quotient_ne_zero (fun _ hw => ModularForm.eta_ne_zero hw) hRow z hz

theorem coord71_diff (c z : ℂ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (coord71F c) z := by
  have hh : DifferentiableAt ℂ coord71H z := eta50_quotient_diff hRow hz
  have hu := (sunU_regular z hz).2
  exact (hh.sub hu).add ((hu.div hh (coord71_ne hz)).const_mul c)

theorem coord71_level {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (c : ℂ) (M : IntMat) (hm : InW10 1 M) (z : ℂ) (hz : 0 < z.im) :
    coord71F c (fracAct M z) = coord71F c z := by
  have he : coord71H (fracAct M z) = coord71H z :=
    h.newman hRow h_newman (M 0 0) (M 0 1) (M 1 0) (M 1 1)
      (by simpa [Matrix.det_fin_two] using hm.1) hm.2.2.2 z hz
  unfold coord71F
  rw [he, sunU_level h M hm z hz]

theorem coord71_two (c : ℂ)
    (h₂ : ∀ z : ℂ, 0 < z.im → coord71H z * coord71H (fracAct sunTwo z) = c * sunU z)
    (z : ℂ) (hz : 0 < z.im) : coord71F c (fracAct sunTwo z) = coord71F c z := by
  have h₁ := coord71_ne hz
  have hw := coord71_ne (positive_action sunTwo z
    (by norm_num [sunTwo, Matrix.det_fin_two]) hz).2
  unfold coord71F
  rw [sunU_two z hz, ← mul_div_assoc, ← mul_div_assoc, ← h₂ z hz]
  field_simp <;> ring

theorem coord71_F_limits (c d : ℂ) (hd : d ≠ 0)
    (h₁₀ : ∀ z : ℂ, 0 < z.im → coord71H z * coord71H (fracAct sunTen z) = d)
    (ha : Tendsto (fun z : ℍ => coord71H z - sunU z) atImInfty (𝓝 (-1)))
    (hi : Tendsto (fun z : ℍ => 1 / coord71H z) atImInfty (𝓝 0)) :
    Tendsto (fun z : ℍ => coord71F c z) atImInfty (𝓝 (-1 + c)) ∧
    Tendsto (fun z : ℍ => coord71F c (fracAct sunTen z)) atImInfty (𝓝 (c * (25/d))) := by
  have hr : Tendsto (fun z : ℍ => sunU z / coord71H z) atImInfty (𝓝 1) := by
    have he := (tendsto_const_nhds (x := (1 : ℂ)) (f := atImInfty)).sub (ha.mul hi)
    rw [mul_zero, sub_zero] at he
    refine he.congr' (Eventually.of_forall fun z => ?_)
    have hn := coord71_ne z.im_pos
    field_simp <;> ring
  constructor
  · simpa only [mul_one] using ha.add (hr.const_mul c)
  have hp := hr.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  have hm := (hi.const_mul d).sub ((hi.mul hp).const_mul 25)
  have ht := hm.add ((hp.const_mul (25/d)).const_mul c)
  rw [mul_zero, zero_mul, mul_zero, sub_zero, zero_add, inv_one, mul_one] at ht
  refine ht.congr' (Eventually.of_forall fun z => ?_)
  have hn := coord71_ne z.im_pos
  have hu := (sunU_regular z z.im_pos).1
  have hw : coord71H (fracAct sunTen z) = d / coord71H z :=
    (eq_div_iff hn).mpr (by rw [mul_comm]; exact h₁₀ z z.im_pos)
  unfold coord71F
  dsimp only
  rw [hw, sunU_ten z z.im_pos]
  field_simp <;> ring

theorem coord71_identify (c : ℂ)
    (hf : ∀ z : ℂ, 0 < z.im → coord71F c z = -1 + c)
    (ha : Tendsto (fun z : ℍ => coord71H z - sunU z) atImInfty (𝓝 (-1)))
    (hb : Tendsto (fun z : ℍ => (coord71H z - sunU z + 1) * coord71H z)
      atImInfty (𝓝 4)) :
    c = -4 ∧ ∀ z : ℂ, 0 < z.im → coord71H z + 4 ≠ 0 ∧ sunU z = uOfH (coord71H z) := by
  have he (z : ℂ) (hz : 0 < z.im) :
      (coord71H z - sunU z + 1) * coord71H z = c * (coord71H z - sunU z) := by
    have hh := hf z hz
    have hn := coord71_ne hz
    unfold coord71F at hh
    field_simp at hh
    linear_combination hh
  have hd : (4 : ℂ) = c * (-1) :=
    tendsto_nhds_unique hb ((ha.const_mul c).congr' (Eventually.of_forall
      fun z => (he z z.im_pos).symm))
  have hc : c = -4 := by linear_combination hd
  refine ⟨hc, fun z hz => ?_⟩
  have ht := he z hz
  rw [hc] at ht
  have hn : coord71H z + 4 ≠ 0 := by
    intro hh
    have h0 : coord71H z = -4 := by linear_combination hh
    rw [h0] at ht
    have h1 : (4 : ℂ) = 0 := by linear_combination -ht
    norm_num at h1
  exact ⟨hn, (eq_div_iff hn).mpr (by linear_combination -ht)⟩

end
end Q494.Modular


