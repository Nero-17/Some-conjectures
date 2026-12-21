import KernelBranch
import Mathlib.NumberTheory.LSeries.Nonvanishing

open Set Filter Complex
open scoped Topology
namespace FujiiPaper

theorem beta_positive_zero_re (hRH : BetaCriticalLine) {z : ℂ} (hz : 0 < z.re)
    (he : dirichletBeta z = 0) : z.re = 1/2 := by
  apply hRH z hz _ he
  by_contra! h
  by_cases h1 : z = 1
  · subst z
    exact (dirichletBeta_ne_zero_of_real_pos (s := 1) zero_lt_one) (by simpa using he)
  · let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr h1) h he

noncomputable def shiftedKernelIntegrand (kernel : MellinFamily) (a r u y : ℝ) (z : ℂ) : ℂ :=
  -(logDeriv dirichletBeta (z+u) * mellin (fun t => (kernel.K a r t : ℂ)) z) *
    Complex.exp (z*y)

theorem shiftedKernel_differentiableAt (kernel : MellinFamily) {a r u y : ℝ}
    (ha : 0 < a) (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) (hn : dirichletBeta (z+u) ≠ 0) :
    DifferentiableAt ℂ (shiftedKernelIntegrand kernel a r u y) z := by
  obtain ⟨F,hF,_,hm⟩ := kernel_mellin_analytic kernel ha hr
  have hM := (hF z hz).differentiableAt.congr_of_eventuallyEq (f₁ := mellin (fun t => (kernel.K a r t : ℂ)))
    (by filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw using (hm w hw).symm)
  have hd : DifferentiableAt ℂ (logDeriv dirichletBeta) (z+u) :=
    ((dirichletBeta_entire _).deriv.differentiableAt.div (dirichletBeta_entire _).differentiableAt hn)
  exact (((hd.comp z (differentiableAt_id.add_const _)).mul hM).neg).mul
    ((differentiableAt_id.mul_const _).cexp)

/-- For the large-shift part of the Mellin integral there is no pole between
7/16 and 2, at any truncation height. -/
theorem shiftedKernel_rectangle_no_poles (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r u y : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : 1/8 ≤ u) (H : ℝ) :
    let f := shiftedKernelIntegrand kernel a r u y
    (∫ x : ℝ in (7/16)..2, f (x+(-H:ℝ)*I)) - (∫ x : ℝ in (7/16)..2, f (x+H*I)) +
      I • (∫ t : ℝ in -H..H, f (2+t*I)) - I • (∫ t : ℝ in -H..H, f (7/16+t*I)) = 0 := by
  intro f
  let z : ℂ := ⟨7/16,-H⟩
  let w : ℂ := ⟨2,H⟩
  have hrect : DifferentiableOn ℂ f (Complex.reProdIm (uIcc z.re w.re) (uIcc z.im w.im)) := by
    intro s hs
    have hx := hs.1
    change s.re ∈ uIcc (7/16:ℝ) 2 at hx
    rw [uIcc_of_le (by norm_num)] at hx
    have hshift : 1/2 < (s+(u:ℂ)).re := by simp only [Complex.add_re,Complex.ofReal_re]; linarith [hx.1]
    apply (shiftedKernel_differentiableAt kernel ha hr (by linarith [hx.1]) _).differentiableWithinAt
    intro he
    have := beta_positive_zero_re hRH (by linarith : 0 < (s+(u:ℂ)).re) he
    linarith
  simpa [z,w] using integral_boundary_rect_eq_zero_of_differentiableOn f z w hrect

theorem shiftedKernel_pole_limit (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : ℂ) (u y : ℝ) (hp : 0 < (ρ-u).re) :
    Tendsto (fun z : ℂ => (z-(ρ-u))*shiftedKernelIntegrand kernel a r u y z) (𝓝[≠] (ρ-u))
      (𝓝 (-(betaMultiplicity ρ : ℂ) * (mellin (fun t => (kernel.K a r t : ℂ)) (ρ-u) *
        Complex.exp ((ρ-u)*y)))) := by
  let M := mellin (fun t => (kernel.K a r t : ℂ))
  obtain ⟨F,hF,_,hm⟩ := kernel_mellin_analytic kernel ha hr
  have hc : ContinuousAt M (ρ-u) := (hF _ hp).continuousAt.congr (by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp] with w hw using hm w hw)
  have h := beta_contour_coefficient (M := fun z => M z * Complex.exp (z*y)) ρ (u:ℂ)
    (hc.mul (by fun_prop))
  apply h.congr'
  apply Eventually.of_forall
  intro z
  dsimp only [shiftedKernelIntegrand,logDeriv,Pi.div_apply,M]
  ring

theorem shifted_zero_crosses_small (hRH : BetaCriticalLine) {ρ : ℂ} (hp : 0 < ρ.re)
    (he : dirichletBeta ρ = 0) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/8) :
    1/4 < (ρ-u).re ∧ (ρ-u).re < 2 := by
  simp only [Complex.sub_re,Complex.ofReal_re,beta_positive_zero_re hRH hp he]
  constructor <;> linarith

end FujiiPaper
