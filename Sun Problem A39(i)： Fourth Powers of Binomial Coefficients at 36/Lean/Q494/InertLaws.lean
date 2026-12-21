import Q494.InertN
import Q494.SunLaws

namespace Q494.Modular
open Q494.Eta Filter Topology
noncomputable section

theorem inertSunN_slash_analytic {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) (p : ℕ) (M : IntMat)
    (hd : 0 < M.det) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (slashEven (p-1) (inertSunN p) M) z := by
  have hr (i : Fin 2) : AnalyticAt ℂ (rowValue M i) z :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  obtain ⟨hne,hpos⟩ := positive_action M z hd hz
  have ha : AnalyticAt ℂ (fracAct M) z := (hr 0).div (hr 1) hne
  exact (analyticAt_const.div ((hr 1).pow (2*(p-1))) (pow_ne_zero _ hne)).mul
    ((inertSunN_analytic h p hpos).comp ha)

set_option maxHeartbeats 600000 in
theorem inertSunN_slash {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) {p : ℕ} (hp : Odd p)
    {g χ : ℤ} (hl : cmLabel g χ) {W : IntMat} (hw : InW10 g W)
    (z : ℂ) (hz : 0 < z.im) :
    slashEven (p-1) (inertSunN p) W z = inertSunN p z := by
  have hd := (sunU_labels h sunU_two sunU_ten hl hw).1
  have hs : (χ : ℂ)^(p-1) = 1 := by
    have hsq : (χ : ℂ)^2 = 1 := by
      rcases hl with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
    obtain ⟨m,hm⟩ := hp
    rw [show p-1 = 2*m by omega, pow_mul, hsq, one_pow]
  by_contra he
  have hdiff := (inertSunN_slash_analytic h p W hd hz).continuousAt.sub
    (inertSunN_analytic h p hz).continuousAt
  apply actualX_order_ne_top hz
  apply analyticOrderAt_eq_top.mpr
  have hu : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  filter_upwards [hu, hdiff.eventually_ne (sub_ne_zero.mpr he)] with w hwpos hne
  change actualX w = 0
  by_contra hx
  apply hne
  apply sub_eq_zero.mpr
  have hy : actualX (fracAct W w) ≠ 0 := by
    rw [sun_actual_invariant h hl hw w hwpos]
    exact hx
  obtain ⟨ht,hθ,_⟩ := sun_actual_signs h hl hw w hwpos
  unfold slashTwo at hθ
  rw [slashEven, inertSunN_eq p hy, inertSunN_eq p hx, ht, pow_mul,
    ← div_pow, ← mul_assoc, ← mul_pow, hθ, mul_pow, hs, one_mul]

end
end Q494.Modular
