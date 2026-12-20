import Q494.T1SplitCMJoin
import Q494.EtaCMAxis
import Q494.EtaInvolution

namespace Q494.Modular
open Filter Topology

theorem positive_action (M : IntMat) (z : ℂ) (hd : 0 < M.det) (hz : 0 < z.im) :
    rowValue M 1 z ≠ 0 ∧ 0 < (fracAct M z).im := by
  have he : (rowValue M 0 z).im * (rowValue M 1 z).re -
      (rowValue M 0 z).re * (rowValue M 1 z).im = (M.det : ℝ) * z.im := by
    simp [rowValue, Complex.mul_re, Complex.mul_im, Matrix.det_fin_two]
    <;> ring
  have hp : 0 < (M.det : ℝ) * z.im := mul_pos (by exact_mod_cast hd) hz
  have hn : rowValue M 1 z ≠ 0 := by
    intro h
    rw [← he, h] at hp
    simp at hp
  refine ⟨hn, ?_⟩
  rw [fracAct, Complex.div_im]
  have hpos := div_pos hp (Complex.normSq_pos.mpr hn)
  rw [← he] at hpos
  convert hpos using 1
  <;> ring

theorem act_derivative (M : IntMat) (z : ℂ) (hn : rowValue M 1 z ≠ 0) :
    HasDerivAt (fracAct M) ((M.det : ℂ) / rowValue M 1 z ^ 2) z := by
  have hr (i : Fin 2) : HasDerivAt (rowValue M i) (M i 0 : ℂ) z := by
    simpa only [rowValue, mul_one, id_eq] using
      (((hasDerivAt_id' z).const_mul (M i 0 : ℂ)).add_const (M i 1 : ℂ))
  have h := (hr 0).div (hr 1) hn
  have he : (M 0 0 : ℂ) * rowValue M 1 z - rowValue M 0 z * (M 1 0 : ℂ) = M.det := by
    simp [rowValue, Matrix.det_fin_two]; ring
  rw [he] at h
  exact h

noncomputable def sunTheta (u : ℂ → ℂ) (z : ℂ) :=
  -(deriv u z / u z) / (2 * Real.pi * Complex.I)

noncomputable def sunT (u : ℂ → ℂ) (z : ℂ) := 1 / Eta.xOfU (u z)

noncomputable def sunH (u : ℂ → ℂ) (z : ℂ) := sunT u z * sunTheta u z

set_option maxHeartbeats 800000 in
theorem sun_action (u : ℂ → ℂ) (M : IntMat) (z : ℂ) (hd : 0 < M.det)
    (hz : 0 < z.im) (hu : u z ≠ 0) (hdu : DifferentiableAt ℂ u z)
    (hdw : DifferentiableAt ℂ u (fracAct M z)) (χ : ℤ)
    (he : (χ = 1 ∧ ∀ w : ℂ, 0 < w.im → u (fracAct M w) = u w) ∨
      (χ = -1 ∧ ∀ w : ℂ, 0 < w.im → u (fracAct M w) = 25 / u w)) :
    sunT u (fracAct M z) = sunT u z ∧ slashTwo (sunTheta u) M z = (χ : ℂ)*sunTheta u z ∧
      slashTwo (sunH u) M z = (χ : ℂ)*sunH u z := by
  have hw := hdw.hasDerivAt.comp z (act_derivative M z (positive_action M z hd hz).1)
  have hnh : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have ht : sunT u (fracAct M z) = sunT u z := by
    unfold sunT
    rcases he with ⟨_,h⟩|⟨_,h⟩
    · rw [h z hz]
    · rw [h z hz, Eta.x_invariant]
  have hθ : slashTwo (sunTheta u) M z = (χ : ℂ)*sunTheta u z := by
    unfold slashTwo sunTheta
    rcases he with ⟨rfl,h⟩|⟨rfl,h⟩
    · have e : u ∘ fracAct M =ᶠ[𝓝 z] u := hnh.mono h
      have hdv := hw.unique (hdu.hasDerivAt.congr_of_eventuallyEq e)
      rw [h z hz, ← hdv, Int.cast_one]
      ring
    · have e : u ∘ fracAct M =ᶠ[𝓝 z] (fun w => 25 / u w) := hnh.mono h
      have hdv := hw.unique (((hasDerivAt_const z (25 : ℂ)).div hdu.hasDerivAt hu).congr_of_eventuallyEq e)
      rw [h z hz, Int.cast_neg, Int.cast_one]
      generalize (M.det : ℂ) / rowValue M 1 z ^ 2 = d at hdv ⊢
      have e' : d * deriv u (fracAct M z) = -25 * deriv u z / u z ^ 2 := by
        rw [mul_comm, hdv]; ring
      rw [show d * (-(deriv u (fracAct M z) / (25 / u z)) / (2 * Real.pi * Complex.I)) =
        -(d * deriv u (fracAct M z) / (25 / u z)) / (2 * Real.pi * Complex.I) by ring, e']
      congr 1
      <;> field_simp <;> ring
  refine ⟨ht,hθ,?_⟩
  unfold slashTwo at hθ
  unfold slashTwo sunH
  rw [ht, mul_left_comm, hθ]
  ring

end Q494.Modular
