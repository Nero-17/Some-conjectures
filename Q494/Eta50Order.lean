import Q494.SunInvH

namespace Q494.Modular
open Q494.Eta Filter Topology

variable {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}

theorem sunInvH_zero_iff (h : RouseWebb ModularForm.eta ord)
    {z : ℂ} (hz : 0 < z.im) : sunInvH z = 0 ↔ actualX z = 0 := by
  constructor
  · intro he
    by_contra hx
    exact (div_ne_zero hx (sun_theta_ne h hz hx)) he
  · intro hx
    simp [sunInvH, hx]

theorem sunInvH_simple_zero (h : RouseWebb ModularForm.eta ord)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z = 0) :
    analyticOrderAt sunInvH z = 1 := by
  obtain ⟨h4,h3⟩ := sun_order_zero h hz hx
  have ho4 : analyticOrderAt actualX z = ((4 : ℕ) : ENat) := by simpa using h4
  have ho3 : analyticOrderAt (sunTheta sunU) z = ((3 : ℕ) : ENat) := by simpa using h3
  obtain ⟨a,ha,haz,hfa⟩ := (actualX_analytic hz).analyticOrderAt_eq_natCast.mp ho4
  obtain ⟨b,hb,hbz,hgb⟩ := (sunTheta_analytic hz).analyticOrderAt_eq_natCast.mp ho3
  change analyticOrderAt sunInvH z = ((1 : ℕ) : ENat)
  refine (sunInvH_analytic h z hz).analyticOrderAt_eq_natCast.mpr
    ⟨fun w => a w / b w, ha.div hb hbz, div_ne_zero haz hbz, ?_⟩
  filter_upwards [hfa,hgb] with w hw hv
  simp only [sunInvH, hw, hv, smul_eq_mul, pow_one]
  by_cases he : w-z = 0
  · simp [he]
  · rw [show (w-z)^4 * a w = (w-z)^3 * ((w-z)*a w) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 3 he), mul_div_assoc]

end Q494.Modular
