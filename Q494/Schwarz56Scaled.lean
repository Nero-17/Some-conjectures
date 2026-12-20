import Q494.Transfer56Regular
import Q494.Transfer56Jet

namespace Q494.Modular
open Function Filter Topology UpperHalfPlane Q494.Eta

theorem schwarz56_scaled :
    let c := 2 * (Real.pi : ℂ) * Complex.I
    Tendsto (fun z : ℍ => Periodic.qParam 1 (z : ℂ) * deriv actualX (z : ℂ))
      atImInfty (𝓝 (-c)) ∧
    Tendsto (fun z : ℍ => Periodic.qParam 1 (z : ℂ) * deriv (deriv actualX) (z : ℂ))
      atImInfty (𝓝 (c^2)) ∧
    Tendsto (fun z : ℍ => Periodic.qParam 1 (z : ℂ) * deriv (deriv (deriv actualX)) (z : ℂ))
      atImInfty (𝓝 (-(c^3))) := by
  let c := 2 * (Real.pi : ℂ) * Complex.I
  have hq : Tendsto (fun z : ℍ => Periodic.qParam 1 (z : ℂ)) atImInfty (𝓝 0) :=
    digit_principal_q
  have h1 := schwarzShift_analytic transfer56_regular_analytic
  have h2 := schwarzShift_analytic h1
  have h3 := schwarzShift_analytic h2
  have a := (h1.continuousAt.tendsto.comp hq).const_mul c
  have b := (h2.continuousAt.tendsto.comp hq).const_mul (c^2)
  have d := (h3.continuousAt.tendsto.comp hq).const_mul (c^3)
  have e : schwarzShift scaledX 0 = -1 := by simp [schwarzShift, scaledX_zero]
  have f : schwarzShift (schwarzShift scaledX) 0 = 1 := by simp [schwarzShift, scaledX_zero]
  have g : schwarzShift (schwarzShift (schwarzShift scaledX)) 0 = -1 := by
    simp [schwarzShift, scaledX_zero]
  rw [e, mul_neg_one] at a
  rw [f, mul_one] at b
  rw [g, mul_neg_one] at d
  refine ⟨a.congr' ?_, b.congr' ?_, d.congr' ?_⟩
  · filter_upwards [transfer56_jet] with z hz using hz.1.symm
  · filter_upwards [transfer56_jet] with z hz using hz.2.1.symm
  · filter_upwards [transfer56_jet] with z hz using hz.2.2.symm

end Q494.Modular
