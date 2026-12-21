import Q494.Sun
import Q494.Eta50Actual
import Q494.Inert50Actual
import Q494.PhiThetaCM
import Q494.EtaCMClosed
import Q494.Dougall50

namespace Q494.Modular
open Q494.Eta Q494.Eta.XCert PowerSeries Filter Function
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

theorem sun_identify_coefficients {e : PowerSeries ℤ} (a : CuspIntData e)
    (ha : ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) =
      (franelFourth n : ℂ)) : a.F = PowerSeries.mk franelFourth := by
  ext n
  rw [coeff_mk]
  have h := ha n
  rw [coeff_map] at h
  exact Int.cast_injective (α := ℂ) h

theorem sun_join_actual {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord)
    {e : PowerSeries ℤ} (a : CuspIntData e)
    (ha : a.F = PowerSeries.mk franelFourth)
    (hΘ : (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) (subst (X*a.B) a.F)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (ht : (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (X*a.B)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (hc : ∀ (p : ℕ) [Fact p.Prime], 7 < p →
      (∃ T b, SplitHeckeInput p T b) ∧ DoubleW p ∧ WeightedJet p) :
    (∀ p : ℕ, p.Prime → 5 < p → SunUnweighted p) ∧
    (∀ p : ℕ, p.Prime → Odd p → SunWeighted p) ∧
    (∀ n : ℕ, 0 < n → (n : ℤ) ∣ V n) := by
  have htcm := (sun_cm_values_of_equation (cubic_correspondence h cmTau cmTau_im_pos)).1
  have hz : constantCoeff (X*a.B) = 0 := by simp
  have hb : constantCoeff (subst (X*a.B) a.F) = 1 := by
    rw [← cuspSubst_apply _ hz]
    exact cusp_const_subst _ hz _ a.f0
  have hal (p : ℕ) (hp : p.Prime) (hp7 : 7 < p) :
      (∃ T b, SplitHeckeInput p T b) ∧ DoubleW p ∧ WeightedJet p := by
    letI : Fact p.Prime := ⟨hp⟩
    exact hc p hp7
  refine sun_from_correspondences (dougall_cleared_of_five_four dougall_five_four)
    (fun p hp hp7 _ => (hal p hp hp7).1) ?_
    (fun p hp hp7 => (hal p hp hp7).2.1) (fun p hp hp7 => (hal p hp hp7).2.2)
  intro p inst hp7 hj
  exact inert50_actual h hp7 hj (subst (X*a.B) a.F) a.B a.b0 hb
    (congrArg (subst (X*a.B)) ha) htcm hΘ ht

#print axioms dougall_five_four
#print axioms paule_schneider_unconditional
#print axioms inert50_actual
#print axioms sun_join_actual
end Q494.Modular
