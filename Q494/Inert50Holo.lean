import Q494.InertLaws
import Q494.InertCusp

namespace Q494.Modular
open UpperHalfPlane Filter Topology Function
open scoped Manifold UpperHalfPlane

theorem inertSunClear_holo {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) (p : ℕ) (D : ℂ → ℂ)
    (hD : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ D z) (d : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ =>
      inertClear (p-1) (inertSunN p) D d z) := by
  intro z
  have hd (i : Option (ZMod 31)) : 0 < (hecke 31 i).det := by
    cases i <;> norm_num [hecke, Matrix.det_fin_two]
  have ha := inertClear_diff (p-1) (inertSunN p) D d z z.im_pos
    (fun i => (inertSunN_slash_analytic h p _ (hd i) z.im_pos).differentiableAt)
    (hD z z.im_pos)
  exact ha.mdifferentiableAt.comp z (UpperHalfPlane.mdifferentiable_coe z)

end Q494.Modular
