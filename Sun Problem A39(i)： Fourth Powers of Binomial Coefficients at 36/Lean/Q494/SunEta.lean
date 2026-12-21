import Q494.SunAction
import Q494.EtaCriterion
import Q494.EtaCMJoin

namespace Q494.Modular
open Q494.Eta

noncomputable def sunU := quotient ModularForm.eta uRow

theorem sunU_regular (z : ℂ) (hz : 0 < z.im) :
    sunU z ≠ 0 ∧ DifferentiableAt ℂ sunU z := by
  have hm (m : ℕ) (h : 0 < m) : 0 < ((m : ℂ)*z).im := by
    simpa using mul_pos (show (0 : ℝ) < m by exact_mod_cast h) hz
  have he (m : ℕ) (h : 0 < m) :
      ModularForm.eta ((m : ℂ)*z) ≠ 0 ∧
      DifferentiableAt ℂ (fun w => ModularForm.eta ((m : ℂ)*w)) z := by
    refine ⟨ModularForm.eta_ne_zero (hm m h), ?_⟩
    exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (hm m h)).comp z
      (((hasDerivAt_id' z).differentiableAt.const_mul (m : ℂ)))
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  have h5 := he 5 (by decide)
  have h10 := he 10 (by decide)
  norm_num at h1 h2 h5 h10
  unfold sunU quotient uRow
  norm_num
  constructor
  · exact ⟨⟨⟨pow_ne_zero _ h1.1,pow_ne_zero _ h2.1⟩,pow_ne_zero _ h5.1⟩,pow_ne_zero _ h10.1⟩
  · exact (((h1.2.pow 2).mul (h2.2.pow 2)).mul ((h5.2.pow 2).inv (pow_ne_zero _ h5.1))).mul
      ((h10.2.pow 2).inv (pow_ne_zero _ h10.1))

theorem sunU_action (M : IntMat) (z : ℂ) (hd : 0 < M.det)
    (hz : 0 < z.im) (χ : ℤ)
    (he : (χ = 1 ∧ ∀ w : ℂ, 0 < w.im → sunU (fracAct M w) = sunU w) ∨
      (χ = -1 ∧ ∀ w : ℂ, 0 < w.im → sunU (fracAct M w) = 25 / sunU w)) :
    sunT sunU (fracAct M z) = sunT sunU z ∧
    slashTwo (sunTheta sunU) M z = (χ : ℂ)*sunTheta sunU z ∧
    slashTwo (sunH sunU) M z = (χ : ℂ)*sunH sunU z :=
  sun_action sunU M z hd hz (sunU_regular z hz).1 (sunU_regular z hz).2
    (sunU_regular _ (positive_action M z hd hz).2).2 χ he

theorem sunU_level {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (M : IntMat) (hm : InW10 1 M) (z : ℂ) (hz : 0 < z.im) :
    sunU (fracAct M z) = sunU z := by
  exact h.newman uRow u_newman (M 0 0) (M 0 1) (M 1 0) (M 1 1)
    (by simpa [Matrix.det_fin_two] using hm.1) hm.2.2.2 z hz

theorem sunU_inert {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (M : IntMat) (hm : InW10 1 M) :
    let w := fracAct !![1,-3;0,31] (cmRadical/10)
    slashTwo (sunTheta sunU) M w = sunTheta sunU w ∧ sunT sunU (fracAct M w) = sunT sunU w := by
  have hz := (positive_action !![1,-3;0,31] (cmRadical/10)
    (by norm_num [Matrix.det_fin_two]) cmTau_im_pos).2
  have he := sunU_action M _ (by rw [hm.1]; decide) hz 1 (.inl ⟨rfl, sunU_level h M hm⟩)
  exact ⟨by simpa using he.2.1,he.1⟩

end Q494.Modular
