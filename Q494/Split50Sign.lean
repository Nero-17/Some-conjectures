import Q494.SunLaws
import Q494.T1SplitCMJoin

namespace Q494.Modular
open Q494.Eta

theorem split50_cmSignLaw {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) {p : ℕ} (hp : p.Prime) :
    cmSignLaw p (sunH sunU) := by
  intro g χ hl W hw i
  have hd : (hecke p i).det = (p : ℤ) := by
    cases i <;> simp [hecke, Matrix.det_fin_two]
  have hpos : 0 < (hecke p i).det := by
    rw [hd]
    exact_mod_cast hp.pos
  have hz : 0 < (cmRadical / 10).im := by
    norm_num [cmRadical, Complex.div_im, Complex.normSq_apply]
    <;> positivity
  exact (sun_actual_signs h hl hw _
    (positive_action (hecke p i) _ hpos hz).2).2.2

end Q494.Modular
