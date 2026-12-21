import RectangleIndex
import WeightedPoles

open Set Complex MeasureTheory
namespace FujiiPaper

theorem rectBoundary_partial_fractions {l h b t : ℝ} (hx : l ≤ h) (hy : b ≤ t)
    (S : Finset ℂ) (A R f : ℂ → ℂ)
    (hS : ∀ p ∈ S, l < p.re ∧ p.re < h ∧ b < p.im ∧ p.im < t)
    (hR : AnalyticOnNhd ℂ R (reProdIm (Icc l h) (Icc b t)))
    (he : ∀ z ∈ reProdIm (Icc l h) (Icc b t), z ∉ S → f z = (∑ p ∈ S, A p/(z-p))+R z) :
    rectBoundary l h b t f = (2*(Real.pi:ℂ)*I)*∑ p ∈ S, A p := by
  let Q := reProdIm (Icc l h) (Icc b t)
  let P := fun z : ℂ => ∑ p ∈ S, A p/(z-p)
  have edge (γ : ℝ → ℂ) (v w : ℝ) (hc : Continuous γ)
      (hm : MapsTo γ (uIcc v w) Q) (hn : ∀ x ∈ uIcc v w, γ x ∉ S) :
      (∫ x in v..w, f (γ x)) = (∫ x in v..w, P (γ x)) + ∫ x in v..w, R (γ x) := by
    rw [← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr (fun x hx => he _ (hm hx) (hn x hx))
    · apply ContinuousOn.intervalIntegrable
      exact continuousOn_finset_sum _ (fun p hp => continuousOn_const.div
        (hc.continuousOn.sub continuousOn_const) (fun x hx => sub_ne_zero.mpr (fun h => hn x hx (h ▸ hp))))
    · exact (hR.continuousOn.comp hc.continuousOn hm).intervalIntegrable
  have hor (v : ℝ) (hv : v ∈ Icc b t) (hv' : ∀ p ∈ S, v ≠ p.im) :=
    edge (fun x => (x:ℂ)+v*I) l h (by fun_prop) (fun x he => by
      rw [uIcc_of_le hx] at he
      exact ⟨by simpa [Complex.mul_re] using he,by simpa [Complex.mul_im] using hv⟩)
      (fun x _ hp => hv' _ hp (by simp [Complex.mul_im]))
  have ver (v : ℝ) (hv : v ∈ Icc l h) (hv' : ∀ p ∈ S, v ≠ p.re) :=
    edge (fun x => (v:ℂ)+x*I) b t (by fun_prop) (fun x he => by
      rw [uIcc_of_le hy] at he
      exact ⟨by simpa [Complex.mul_re] using hv,by simpa [Complex.mul_im] using he⟩)
      (fun x _ hp => hv' _ hp (by simp [Complex.mul_re]))
  have hzero : rectBoundary l h b t R = 0 := by
    apply integral_boundary_rect_eq_zero_of_differentiableOn R (⟨l,b⟩ : ℂ) (⟨h,t⟩ : ℂ)
    simpa [uIcc_of_le hx,uIcc_of_le hy] using hR.differentiableOn
  have hs := rectBoundary_finite_poles S A hS
  change rectBoundary l h b t P = _ at hs
  rw [← hs,← add_zero (rectBoundary l h b t P),← hzero]
  unfold rectBoundary
  rw [hor b ⟨le_rfl,hy⟩ (fun p hp => (hS p hp).2.2.1.ne),
    hor t ⟨hy,le_rfl⟩ (fun p hp => (hS p hp).2.2.2.ne'),
    ver h ⟨hx,le_rfl⟩ (fun p hp => (hS p hp).2.1.ne'),
    ver l ⟨le_rfl,hx⟩ (fun p hp => (hS p hp).1.ne)]
  ring

/-- Finite contour shift through the critical line. The set consists of
the translated poles, and the coefficient uses the original beta zero. -/
theorem kernel_small_shift_rectangle (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r u H : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : 0 ≤ u) (hu' : u ≤ 1/8)
    (hH : 0 < H) (y : ℝ)
    (havoid : ∀ s : ℂ, 1/4 ≤ s.re → (s.im = H ∨ s.im = -H) → dirichletBeta s ≠ 0) :
    ∃ S : Finset ℂ, (∀ p, p ∈ S ↔ 1/4 ≤ p.re ∧ p.re ≤ 2 ∧ |p.im| ≤ H ∧ dirichletBeta (p+u) = 0) ∧
      rectBoundary (1/4) 2 (-H) H (shiftedKernelIntegrand kernel a r u y) =
        (2*(Real.pi:ℂ)*I)*∑ p ∈ S, -(betaMultiplicity (p+u) : ℂ) *
          (mellin (fun t => (kernel.K a r t : ℂ)) p * Complex.exp (p*y)) := by
  classical
  let Q := reProdIm (Icc (1/4:ℝ) 2) (Icc (-H) H)
  have hQ : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨Z,R,hZ,hR,he⟩ := kernel_compact_partial_fractions kernel ha hr u y hQ
    (fun z hz => by have := hz.1.1; change 1/4 ≤ z.re at this; linarith)
  let S := Z.image (fun ρ : ℂ => ρ-u)
  have mem (p : ℂ) : p ∈ S ↔ p ∈ Q ∧ dirichletBeta (p+u) = 0 := by
    change p ∈ Z.image _ ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨ρ,hρ,rfl⟩
      simpa using (hZ ρ).mp hρ
    · rintro ⟨hp,hβ⟩
      exact ⟨p+u,(hZ _).mpr ⟨by simpa using hp,hβ⟩,add_sub_cancel_right ..⟩
  let A := fun p : ℂ => -(betaMultiplicity (p+u) : ℂ) *
    (mellin (fun t => (kernel.K a r t : ℂ)) p * Complex.exp (p*y))
  refine ⟨S,fun p => ?_,?_⟩
  · rw [mem,abs_le]
    change ((_ ∧ _) ∧ (_ ∧ _)) ∧ _ ↔ _
    tauto
  apply rectBoundary_partial_fractions (by norm_num) (by linarith) S A R
  · intro p hp
    obtain ⟨hpQ,hzero⟩ := (mem p).mp hp
    have hx := hpQ.1.1
    change 1/4 ≤ p.re at hx
    have hpx : 1/4 ≤ (p+(u:ℂ)).re := by simp only [add_re,ofReal_re]; linarith
    have h := shifted_zero_crosses_small hRH (by linarith : 0 < (p+(u:ℂ)).re) hzero hu hu'
    simp only [add_sub_cancel_right] at h
    have hy := hpQ.2
    change -H ≤ p.im ∧ p.im ≤ H at hy
    have hn (heq : p.im = H ∨ p.im = -H) := havoid _ hpx (by simpa using heq) hzero
    exact ⟨h.1,h.2,lt_of_le_of_ne hy.1 (fun e => hn (Or.inr e.symm)),
      lt_of_le_of_ne hy.2 (fun e => hn (Or.inl e))⟩
  · exact hR
  · intro z hz hn
    have hβ : dirichletBeta (z+u) ≠ 0 := fun h => hn ((mem z).mpr ⟨hz,h⟩)
    rw [he z hz hβ]
    congr 1
    dsimp only [S]
    rw [Finset.sum_image]
    · simp [A]
    · intro x _ w _ heq
      exact sub_left_injective heq

end FujiiPaper
