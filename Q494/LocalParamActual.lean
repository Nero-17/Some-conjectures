import Q494.LocalParamPhi
import Q494.SunEta

noncomputable section
namespace Q494.Eta.XCert
open Filter Topology PowerSeries Q494.ParamGerm Function UpperHalfPlane Q494.Modular
set_option maxHeartbeats 2200000

theorem actual_qX_mem :
    ((fun τ : ℍ => Periodic.qParam 1 (τ : ℂ) * actualX (τ : ℂ)),
      PowerSeries.map (Int.castRingHom ℂ) integralX) ∈
        ParamGerm.ring atImInfty (fun τ : ℍ => Periodic.qParam 1 (τ : ℂ)) :=
  integralX_mem (qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 1))
    (fun _ => Complex.exp_ne_zero _) (fun τ : ℍ => (τ : ℂ)) (fun _ => rfl)
    (fun τ => (sunU_regular (τ : ℂ) τ.im_pos).1)

theorem actual_phi (hp : ∀ τ : ℂ, 0 < τ.im → Newton.phi (actualX τ) (actualX (3*τ)) = 0)
    (b : PowerSeries ℤ) (hbi : b * integralX = 1)
    (U V : LaurentSeries ℂ)
    (hU : ((X * PowerSeries.map (Int.castRingHom ℂ) b : PowerSeries ℂ) : LaurentSeries ℂ)*U = 1)
    (hV : ((PowerSeries.subst (X^3) (X * PowerSeries.map (Int.castRingHom ℂ) b) :
      PowerSeries ℂ) : LaurentSeries ℂ)*V = 1) :
    Newton.phi U V = 0 := by
  have hb : constantCoeff b = 1 := by
    simpa only [map_mul,constantCoeff_integralX,mul_one,map_one] using congrArg constantCoeff hbi
  have h : Tendsto (fun τ : ℍ => Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 1)
  refine phi_of_eta h (fun _ => Complex.exp_ne_zero _) (fun τ : ℍ => (τ : ℂ))
    (fun _ => rfl) (fun τ => (sunU_regular (τ : ℂ) τ.im_pos).1) ?_
    (Eventually.of_forall (fun τ => hp (τ : ℂ) τ.im_pos)) b hb hbi U V hU hV
  intro τ
  apply (sunU_regular (3 * (τ : ℂ)) _).1
  simpa using mul_pos (by norm_num : (0 : ℝ) < 3) τ.im_pos

end Q494.Eta.XCert
