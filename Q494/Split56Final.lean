import Q494.Split50Path
import Q494.Split50Modular
import Q494.Jet50Franel
import Q494.Jet50Inverse
import Q494.Curve50Eta
import Q494.Jet56Actual

namespace Q494.Modular
open Q494.Eta Q494.Eta.XCert PowerSeries Filter Function
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000

private theorem split56_rotation (u : PowerSeries ℤ) (hu : constantCoeff u = 1) :
    ∃ r : PowerSeries ℤ, u * (1 + X*r) = 1 := by
  have hi : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)
  obtain ⟨w,hw⟩ := hi.exists_right_inv
  have hw0 := congrArg (constantCoeff (R := ℤ)) hw
  rw [map_mul, hu, one_mul, map_one] at hw0
  have hd : X ∣ w - 1 := by
    rw [← pow_one (X : PowerSeries ℤ)]
    apply X_pow_dvd_iff.mpr
    intro n hn
    have hn0 : n = 0 := by omega
    rw [hn0, coeff_zero_eq_constantCoeff_apply, map_sub, hw0, map_one, sub_self]
  obtain ⟨r,hr⟩ := hd
  exact ⟨r, by rw [← hr, add_comm, sub_add_cancel, hw]⟩

theorem split50_final {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (hrw : RouseWebb ModularForm.eta ord) {e : PowerSeries ℤ} (a : CuspIntData e)
    (he : e * etaB = etaA) (hF : a.F = PowerSeries.mk franelFourth)
    (hΘ : (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) (subst (X*a.B) a.F)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (ht : (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (X*a.B)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    (∃ T b, SplitHeckeInput p T b) ∧ DoubleW p ∧ WeightedJet p := by
  have hp0 := (Fact.out : p.Prime).pos
  obtain ⟨τ,hup,hnx,⟨j,hj⟩,hq,hn,hτ⟩ := split50_path hrw hp0
  obtain ⟨v,hv,_⟩ := jet50_inverse a hp0
  have hz : constantCoeff (X*a.B) = 0 := by simp
  have hu : constantCoeff (a.B * subst (X*a.B) a.F) = 1 := by
    rw [map_mul, a.b0, one_mul, ← cuspSubst_apply _ hz]
    exact cusp_const_subst _ hz _ a.f0
  obtain ⟨r,hr⟩ := split56_rotation _ hu
  obtain ⟨ζ,hζ,htreg,hinf,hfin⟩ := jet56_actual a hΘ ht p τ hτ hup v hv r hr hnx
  exact split50_modular hp hrw hζ r (a.B * subst (X*a.B) a.F) v a.B a.b0
    (curve50_eta_inverse a he) (by rw [hF]) hv a.S a.hs a.s0
    (by rw [← hF]; exact a.hdelta) (jet50_hw hp a.S a.hs a.s0) hq hn τ
    (fun k => sunT sunU (τ k)) (fun i k => traceRoot p (sunH sunU) (hecke p i) (τ k))
    (fun _ => rfl) (fun _ _ => rfl) htreg hinf hfin hup hnx j hj

#print axioms split50_final
end Q494.Modular
