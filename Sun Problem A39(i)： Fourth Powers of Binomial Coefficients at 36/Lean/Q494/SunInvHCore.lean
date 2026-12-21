import Q494.SunEta

namespace Q494.Modular
open Q494.Eta Filter Topology

noncomputable def sunInvH (z : ℂ) := actualX z / sunTheta sunU z

theorem sunInvH_eq (z : ℂ) : sunInvH z = 1 / sunH sunU z := by
  change actualX z / sunTheta sunU z = 1 / (1 / actualX z * sunTheta sunU z)
  simp only [div_eq_mul_inv,one_mul,mul_inv_rev,inv_inv]
  exact mul_comm _ _

theorem sun_quotient_analytic {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (h4 : analyticOrderAt f z = 4) (h3 : analyticOrderAt g z = 3) :
    AnalyticAt ℂ (fun w => f w / g w) z := by
  have ho4 : analyticOrderAt f z = ((4 : ℕ) : ENat) := by simpa using h4
  have ho3 : analyticOrderAt g z = ((3 : ℕ) : ENat) := by simpa using h3
  obtain ⟨a,ha,_,hfa⟩ := hf.analyticOrderAt_eq_natCast.mp ho4
  obtain ⟨b,hb,hbz,hgb⟩ := hg.analyticOrderAt_eq_natCast.mp ho3
  have h : AnalyticAt ℂ (fun w => (w-z) * (a w / b w)) z :=
    (analyticAt_id.sub analyticAt_const).mul (ha.div hb hbz)
  apply h.congr
  filter_upwards [hfa,hgb] with w hw hv
  change (w-z) * (a w / b w) = f w / g w
  rw [hw,hv,smul_eq_mul,smul_eq_mul]
  by_cases he : w-z = 0
  · simp [he]
  · rw [show (w-z)^4 * a w = (w-z)^3 * ((w-z)*a w) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 3 he), mul_div_assoc]

theorem sun_slash_inv_eq (M : IntMat) (z : ℂ) :
    1 / slashTwo (sunH sunU) M z =
      rowValue M 1 z ^ 2 / (M.det : ℂ) * sunInvH (fracAct M z) := by
  rw [sunInvH_eq, slashTwo, one_div, mul_inv_rev, inv_div, one_div, mul_comm]

theorem sun_slash_inv_aux (M : IntMat) (z : ℂ) (hd : 0 < M.det) (hz : 0 < z.im)
    (h : AnalyticAt ℂ sunInvH (fracAct M z)) :
    AnalyticAt ℂ (fun w => 1 / slashTwo (sunH sunU) M w) z := by
  have hr (i : Fin 2) : AnalyticAt ℂ (rowValue M i) z :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have ha : AnalyticAt ℂ (fracAct M) z :=
    (hr 0).div (hr 1) (positive_action M z hd hz).1
  have hm : (M.det : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp_rw [sun_slash_inv_eq]
  exact (((hr 1).pow 2).div analyticAt_const hm).mul (h.comp ha)

end Q494.Modular

