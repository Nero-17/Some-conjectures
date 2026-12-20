import Q494.ModularSlash

namespace Q494
open Q494.Modular Matrix UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

theorem principal_action (W : IntMat) (hw : 0 < W.det) :
    ∃ g : GL (Fin 2) ℝ, g.val = W.map (Int.castRingHom ℝ) ∧
      ∀ z : ℍ, (↑(g • z) : ℂ) = fracAct W z := by
  have hd : 0 < (W.map (Int.castRingHom ℝ)).det := by
    have hcast : (0 : ℝ) < (W.det : ℝ) := by exact_mod_cast hw
    simpa [Matrix.det_fin_two] using hcast
  let g : GL (Fin 2) ℝ := .mkOfDetNeZero _ hd.ne'
  have hg : 0 < g.det.val := hd
  refine ⟨g, rfl, fun z => ?_⟩
  rw [UpperHalfPlane.coe_smul_of_det_pos hg]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, fracAct, rowValue, g,
    Matrix.GeneralLinearGroup.mkOfDetNeZero]

end Q494
