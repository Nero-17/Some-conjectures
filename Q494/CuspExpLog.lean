import Q494.CuspTheta
import Q494.CuspCoordinate

namespace Q494
open PowerSeries

theorem cusp_exp_log (p : ℕ) [Fact p.Prime]
    (V F G : PowerSeries (ZMod (p^2))) (hv : constantCoeff V = 1)
    (hf : constantCoeff F = 1) (hg : constantCoeff G = 0)
    (hd : X^p ∣ F^2 * digitTheta V + V * (F * digitTheta G - G * digitTheta F)) :
    ∃ M : PowerSeries (ZMod (p^2)), ∀ U : PowerSeries (ZMod (p^2)), F * U = G →
      V^p = (∑ k ∈ Finset.range p,
        (-(p : PowerSeries (ZMod (p^2))) * U)^k *
          C ((k.factorial : ZMod (p^2))⁻¹)) + X^p * M := by
  have fu : IsUnit F := isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  obtain ⟨U,hU⟩ := (show F ∣ G from fu.dvd)
  subst G
  rw [map_mul,hf,one_mul] at hg
  have hdu : X^p ∣ digitTheta V + V * digitTheta U := by
    obtain ⟨L,hL⟩ := hd
    obtain ⟨M,hM⟩ := (show F^2 ∣ L from (fu.pow 2).dvd)
    refine ⟨M, ?_⟩
    apply (fu.pow 2).mul_left_cancel
    rw [digitTheta_mul] at hL
    linear_combination hL + X^p * hM
  obtain ⟨M,hM⟩ := cusp_exp_of_theta p V U hv hg hdu
  refine ⟨M, fun U' hU' => ?_⟩
  rw [fu.mul_left_cancel hU']
  exact hM

theorem cusp_franel_exp_log (p : ℕ) [Fact p.Prime]
    (V : PowerSeries (ZMod (p^2))) (hv : constantCoeff V = 1)
    (hd : X^p ∣ (PowerSeries.mk (franelCoeff (p^2)))^2 * digitTheta V +
      V * (PowerSeries.mk (franelCoeff (p^2)) * digitTheta (PowerSeries.mk (logCoeff (p^2))) -
      PowerSeries.mk (logCoeff (p^2)) * digitTheta (PowerSeries.mk (franelCoeff (p^2))))) :
    ∃ M : PowerSeries (ZMod (p^2)), ∀ U : PowerSeries (ZMod (p^2)),
      PowerSeries.mk (franelCoeff (p^2)) * U = PowerSeries.mk (logCoeff (p^2)) →
      V^p = (∑ k ∈ Finset.range p,
        (-(p : PowerSeries (ZMod (p^2))) * U)^k *
          C ((k.factorial : ZMod (p^2))⁻¹)) + X^p * M := by
  refine cusp_exp_log p _ _ _ hv ?_ ?_ hd
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [franelCoeff]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [logCoeff]

end Q494

