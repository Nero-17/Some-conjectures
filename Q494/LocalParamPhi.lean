import Q494.LocalParamIntegralX

namespace Q494.Eta.XCert
open Filter Topology PowerSeries Q494.ParamGerm Function
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
set_option maxHeartbeats 2400000

theorem phi_of_eta (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (τ : ι → ℂ) (hz : ∀ i, z i = Periodic.qParam 1 (τ i))
    (hu : ∀ i, quotient ModularForm.eta uRow (τ i) ≠ 0)
    (hu3 : ∀ i, quotient ModularForm.eta uRow (3 * τ i) ≠ 0)
    (hp : ∀ᶠ i in l, Newton.phi (etaX (τ i)) (etaX (3 * τ i)) = 0)
    (b : PowerSeries ℤ) (hb : constantCoeff b = 1) (hbi : b * integralX = 1)
    (U V : LaurentSeries ℂ)
    (hU : ((X * PowerSeries.map (Int.castRingHom ℂ) b : PowerSeries ℂ) : LaurentSeries ℂ)*U = 1)
    (hV : ((PowerSeries.subst (X^3) (X * PowerSeries.map (Int.castRingHom ℂ) b) :
      PowerSeries ℂ) : LaurentSeries ℂ)*V = 1) :
    Newton.phi U V = 0 := by
  let a : ParamGerm.ring l z := ⟨_,integralX_mem h hn τ hz hu⟩
  let w (i : ι) := z i ^ 3
  have hw : Tendsto w l (𝓝 0) := by simpa [w] using h.pow 3
  have he (i : ι) : w i = Periodic.qParam 1 (3 * τ i) := by
    simpa only [w,hz,Nat.cast_ofNat] using (qParam_multiple (τ i) 3).symm
  let a3 : ParamGerm.ring l w :=
    ⟨_,integralX_mem hw (fun i => pow_ne_zero _ (hn i)) (fun i => 3 * τ i) he hu3⟩
  let c : ParamGerm.ring l z :=
    ⟨_,compose_power h id tendsto_id 3 (by decide) (fun _ => rfl) a3⟩
  refine param_phi_regular h hn a c ?_ integralX b hb hbi rfl rfl _ rfl U V hU hV
  filter_upwards [hp] with i hi
  exact ⟨etaX (τ i), etaX (3 * τ i), rfl, rfl, hi⟩

theorem phi_of_four_roots (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (τ : ι → ℂ) (hz : ∀ i, z i = Periodic.qParam 1 (τ i))
    (hu : ∀ i, quotient ModularForm.eta uRow (τ i) ≠ 0)
    (hu3 : ∀ i, quotient ModularForm.eta uRow (3 * τ i) ≠ 0)
    (B C D : ι → ℂ)
    (hp : ∀ i (y : ℂ), (y-etaX (3 * τ i))*(y-B i)*(y-C i)*(y-D i) =
      Newton.phi (etaX (τ i)) y)
    (b : PowerSeries ℤ) (hb : constantCoeff b = 1) (hbi : b * integralX = 1)
    (U V : LaurentSeries ℂ)
    (hU : ((X * PowerSeries.map (Int.castRingHom ℂ) b : PowerSeries ℂ) : LaurentSeries ℂ)*U = 1)
    (hV : ((PowerSeries.subst (X^3) (X * PowerSeries.map (Int.castRingHom ℂ) b) :
      PowerSeries ℂ) : LaurentSeries ℂ)*V = 1) :
    Newton.phi U V = 0 := by
  refine phi_of_eta h hn τ hz hu hu3 ?_ b hb hbi U V hU hV
  exact Eventually.of_forall (fun i => by rw [← hp, sub_self, zero_mul, zero_mul, zero_mul])

end Q494.Eta.XCert
