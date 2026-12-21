import Q494.Coord71Join
import Q494.DigitTracePrincipal
import Q494.ModularPrincipalActual

namespace Q494.Modular
open Q494.Eta Filter Topology UpperHalfPlane Function

theorem coord71_cusp_values {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) :
    Tendsto (fun z : ℍ => 1 / coord71H z) atImInfty (𝓝 0) ∧
    Tendsto (fun z : ℍ => coord71H (fracAct sunTen z)) atImInfty (𝓝 0) ∧
    Tendsto (fun z : ℍ => coord71H (fracAct sunTen (fracAct sunTwo z)))
      atImInfty (𝓝 (-5)) ∧
    Tendsto (fun z : ℍ => coord71H (fracAct sunTwo z)) atImInfty (𝓝 (-4)) := by
  have hi : Tendsto (fun z : ℍ => 1 / coord71H z) atImInfty (𝓝 0) := coord71_limits.2.2
  have h₂ : Tendsto (fun z : ℍ => coord71H (fracAct sunTwo z)) atImInfty (𝓝 (-4)) := by
    have ha := (tendsto_const_nhds (x := (1 : ℂ))).add (hi.const_mul 5)
    have hb := (tendsto_const_nhds (x := (1 : ℂ))).add (hi.const_mul 4)
    have ht := (ha.const_mul (-4)).div hb (by norm_num)
    norm_num only [mul_zero, add_zero, mul_one, div_one] at ht
    apply ht.congr'
    filter_upwards with z
    obtain ⟨hd,_,he,_⟩ := coord71_actual h z z.im_pos
    have hn := coord71_ne z.im_pos
    rw [he,wTwo]
    change (-4 * (1 + 5 * (1 / coord71H z))) / (1 + 4 * (1 / coord71H z)) = _
    have hden : 1 + 4 * (1 / coord71H z) ≠ 0 := by
      rw [show 1 + 4 * (1 / coord71H z) = (coord71H z + 4) / coord71H z by field_simp]
      exact div_ne_zero hd hn
    apply (div_eq_div_iff hden hd).mpr
    field_simp <;> ring
  refine ⟨hi, ?_, ?_, h₂⟩
  · have ht := hi.const_mul 20
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards with z
    rw [(coord71_actual h z z.im_pos).2.2.2, ← mul_div_assoc, mul_one]
  · have ht := (tendsto_const_nhds (x := (20 : ℂ))).div h₂ (by norm_num)
    norm_num at ht
    apply ht.congr'
    filter_upwards with z
    exact (coord71_actual h _ (positive_action sunTwo z
      (by norm_num [sunTwo,Matrix.det_fin_two]) z.im_pos).2).2.2.2.symm

theorem coord71_plus_order {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) {g χ : ℤ} (hl : cmLabel g χ)
    {W : IntMat} (hw : InW10 g W) :
    Tendsto (fun z : ℍ => Periodic.qParam 1 (z : ℂ) * actualX (fracAct W z))
      atImInfty (𝓝 1) ∧
    Tendsto (fun z : ℍ => sunT sunU (fracAct W z) / Periodic.qParam 1 (z : ℂ))
      atImInfty (𝓝 1) := by
  have hx : Tendsto (fun z : ℍ => Periodic.qParam 1 (z : ℂ) * actualX (fracAct W z))
      atImInfty (𝓝 1) := by
    apply (Eta.XCert.sunX_limit (fun z : ℍ => (z : ℂ)) digit_principal_q).congr'
    filter_upwards with z
    rw [sun_actual_invariant h hl hw z z.im_pos]
  refine ⟨hx, ?_⟩
  have ht := hx.inv₀ one_ne_zero
  rw [inv_one] at ht
  apply ht.congr'
  filter_upwards with z
  change (_ * actualX (fracAct W z))⁻¹ = 1 / actualX (fracAct W z) / _
  rw [one_div, div_eq_mul_inv, mul_inv_rev]

end Q494.Modular

