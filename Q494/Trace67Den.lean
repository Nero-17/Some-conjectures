import Q494.CuspExpLog
import Q494.CuspExp

namespace Q494
open PowerSeries

theorem trace67_den (p : ℕ) [Fact p.Prime]
    (V : PowerSeries (ZMod (p^2))) (hv : constantCoeff V = 1)
    (hd : X^p ∣ (PowerSeries.mk (franelCoeff (p^2)))^2 * digitTheta V +
      V * (PowerSeries.mk (franelCoeff (p^2)) * digitTheta (PowerSeries.mk (logCoeff (p^2))) -
      PowerSeries.mk (logCoeff (p^2)) * digitTheta (PowerSeries.mk (franelCoeff (p^2))))) :
    (∀ n < p, IsUnit (n.factorial : ZMod (p^2)) ∧
      ∀ j < n, IsUnit ((j+1 : ℕ) : ZMod (p^2))) ∧
    (∀ n < p, coeff n (PowerSeries.mk (franelCoeff (p^2)) * V^p) =
      franelCoeff (p^2) n - (p : ZMod (p^2)) * logCoeff (p^2) n) := by
  have hp : p.Prime := Fact.out
  constructor
  · intro n hn
    refine ⟨cusp_factorial_unit hp hn, fun j hj => ?_⟩
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply Nat.Coprime.pow_right
    exact (hp.coprime_iff_not_dvd.mpr (fun h =>
      (show j+1 < p by omega).not_ge (Nat.le_of_dvd (by omega) h))).symm
  have hf : IsUnit (PowerSeries.mk (franelCoeff (p^2))) := by
    apply isUnit_iff_constantCoeff.mpr
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [franelCoeff]
  obtain ⟨U,hU⟩ := (show PowerSeries.mk (franelCoeff (p^2)) ∣
    PowerSeries.mk (logCoeff (p^2)) from hf.dvd)
  obtain ⟨M,hM⟩ := cusp_franel_exp_log p V hv hd
  have he := hM U hU.symm
  rw [cusp_exp_trunc hp] at he
  have htail : X^p ∣ PowerSeries.mk (franelCoeff (p^2)) * V^p -
      (PowerSeries.mk (franelCoeff (p^2)) -
       (p : PowerSeries (ZMod (p^2))) * PowerSeries.mk (logCoeff (p^2))) := by
    refine ⟨PowerSeries.mk (franelCoeff (p^2)) * M, ?_⟩
    rw [he, hU]
    ring
  intro n hn
  have h := PowerSeries.X_pow_dvd_iff.mp htail n hn
  rw [map_sub, sub_eq_zero, map_sub, coeff_mk,
      ← map_natCast (PowerSeries.C (R := ZMod (p^2))) p, coeff_C_mul, coeff_mk] at h
  exact h

end Q494
