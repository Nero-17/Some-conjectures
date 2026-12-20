import Q494.Theta24Expr
import Q494.Theta24ExprX
import Q494.Theta24ExprDelta
import Q494.Theta24Inv
import Q494.Theta24Numerator

namespace Q494.Modular
open Function Filter Topology UpperHalfPlane

private theorem theta24_div (a q d c x : ℂ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hx : q*x = c/a) :
    (d^24 - (c*a)^18) / q^18 / a^36 = (d/a)^24 / (q^18*a^12) - x^18 := by
  have he : x = c/a/q := (eq_div_iff hq).mpr (by rw [mul_comm, hx])
  rw [he]
  field_simp
  <;> ring

theorem theta24_ratio_limit_of_jet (thetaJet_vanishing : 
    Tendsto (fun q : ℂ =>
      (thetaNum.val q ^ 24 - (thetaXNum.val q * (thetaA.val q * thetaB.val q))^18) / q^18)
      (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun z : ℍ => theta24Ratio (z : ℂ) - Eta.xOfU (sunU (z : ℂ))^18)
      atImInfty (𝓝 0) := by
  let q : ℍ → ℂ := fun z => Periodic.qParam 1 (z : ℂ)
  have hq : Tendsto q atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 1)
  have hq' : Tendsto q atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq, Eventually.of_forall fun z => Complex.exp_ne_zero _⟩
  have ha : AnalyticAt ℂ (thetaA*thetaB).val 0 := (thetaA*thetaB).property
  have ht : Tendsto (fun z => theta24A (q z)*theta24B (q z)) atImInfty (𝓝 1) := by
    have h := ha.continuousAt.tendsto.comp hq
    rw [thetaAB_zero] at h
    exact h
  have h := (thetaJet_vanishing.comp hq').div (ht.pow 36) (by simp)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [ht.eventually_ne (by norm_num : (1 : ℂ) ≠ 0)] with z hz
  have hx := theta24X_expr (z : ℂ) z.im_pos
  dsimp only at hx
  rw [mul_assoc (6 * Periodic.qParam 1 (z : ℂ))] at hx
  have htheta : sunTheta sunU (z : ℂ) =
      thetaNum.val (q z) / (theta24A (q z) * theta24B (q z)) :=
    theta24Theta_expr (z : ℂ) z.im_pos
  unfold theta24Ratio
  rw [htheta, theta24Delta_expr]
  exact theta24_div _ (q z) (thetaNum.val (q z)) (thetaXNum.val (q z))
    (Eta.xOfU (sunU (z : ℂ))) hz (Complex.exp_ne_zero _) hx

end Q494.Modular

