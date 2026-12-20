import Q494.InertLaws
import Q494.T1InertLevel
import Q494.EtaCMAxis

namespace Q494.Modular
open Q494.Eta

theorem inertSunN_level {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) {p : ℕ} (hp : Odd p)
    (M : IntMat) (hw : InW10 1 M) :
    slashEven (p-1) (inertSunN p) M (fracAct !![1,-3;0,31] (cmRadical/10)) =
      inertSunN p (fracAct !![1,-3;0,31] (cmRadical/10)) := by
  apply inertSunN_slash h hp (show cmLabel 1 1 from Or.inl ⟨rfl, rfl⟩) hw
  exact (positive_action !![1,-3;0,31] (cmRadical/10)
    (by norm_num [Matrix.det_fin_two]) cmTau_im_pos).2

end Q494.Modular
