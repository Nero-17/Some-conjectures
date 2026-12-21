import Q494.LocalParamEulerBound
import Q494.EtaIntegralX
import Q494.T1InertGermUnit
import Q494.LocalParamCompose

noncomputable section
namespace Q494.Eta.XCert
open Filter Topology PowerSeries Q494.ParamGerm Function
variable {ι : Type*} {l : Filter ι} {z : ι → ℂ}
set_option maxHeartbeats 3000000

def etaX (t : ℂ) : ℂ :=
  quotient ModularForm.eta uRow t + 6 + 25 / quotient ModularForm.eta uRow t

theorem integralX_mem (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (τ : ι → ℂ) (hz : ∀ i, z i = Periodic.qParam 1 (τ i))
    (hu : ∀ i, quotient ModularForm.eta uRow (τ i) ≠ 0) :
    ((fun i => z i * etaX (τ i)), PowerSeries.map (Int.castRingHom ℂ) integralX) ∈
      ParamGerm.ring l z := by
  let e (m : ℕ) (hm : 0 < m) : ParamGerm.ring l z := ⟨_, euler_mem h hn m hm⟩
  let a := (e 1 (by decide) * e 2 (by decide))^2
  let b := (e 5 (by decide) * e 10 (by decide))^2
  have hE (m : ℕ) (hm : 0 < m) (i : ι) : eval l z i (e m hm) = etaEuler (z i) m := rfl
  have hF (m : ℕ) (hm : 0 < m) :
      expansion l z (e m hm) = PowerSeries.map (Int.castRingHom ℂ) (formalEuler m) := rfl
  have hne (i : ι) : eval l z i (a*b) ≠ 0 := by
    have hh := hu i
    rw [eta_u_product, ← hz] at hh
    simp only [a,b,map_mul,map_pow,hE]
    have ha : etaEuler (z i) 1 * etaEuler (z i) 2 ≠ 0 := by
      intro H
      rw [H] at hh
      simp at hh
    have hb : etaEuler (z i) 5 * etaEuler (z i) 10 ≠ 0 := by
      intro H
      rw [H] at hh
      simp at hh
    exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
  let U := PowerSeries.map (Int.castRingHom ℂ) (↑(etaAB_unit.unit⁻¹) : PowerSeries ℤ)
  have hU : expansion l z (a*b) * U = 1 := by
    have hx : (etaA*etaB) * (↑(etaAB_unit.unit⁻¹) : PowerSeries ℤ) = 1 :=
      etaAB_unit.unit.val_inv
    have hy := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hx
    simp only [map_mul,map_one,etaA,etaB,map_pow] at hy
    simp only [a,b,map_mul,map_pow,hF]
    exact hy
  let v : ParamGerm.ring l z := ⟨_,inverse_regular (a*b) hne U hU⟩
  let y := (a^2 + 6*parameter h*(a*b) + 25*parameter h^2*b^2)*v
  have he : ((fun i => z i * etaX (τ i)), PowerSeries.map (Int.castRingHom ℂ) integralX) =
      y.val := by
    apply Prod.ext
    · funext i
      change z i * etaX (τ i) = eval l z i y
      have hv : eval l z i v = (eval l z i (a*b))⁻¹ := rfl
      simp only [y,map_mul,map_add,map_pow,map_ofNat,hv,show eval l z i (parameter h) = z i from rfl]
      rw [← map_mul (eval l z i) a b, ← div_eq_mul_inv, eq_div_iff (hne i)]
      simp only [a,b,map_mul,map_pow,hE,hz]
      exact qX_cross_of_eta (τ i) (hu i)
    · change PowerSeries.map (Int.castRingHom ℂ) integralX = expansion l z y
      simp only [integralX,etaA,etaB,y,a,b,map_mul,map_add,map_pow,map_ofNat,hF,
        PowerSeries.map_X,show expansion l z (parameter h) = X from rfl]
      rfl
  rw [he]
  exact y.property

end Q494.Eta.XCert
