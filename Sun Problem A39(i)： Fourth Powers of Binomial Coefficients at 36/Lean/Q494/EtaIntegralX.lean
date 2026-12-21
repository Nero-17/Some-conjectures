import Q494.EtaIntegral

namespace Q494.Eta.XCert
open PowerSeries
noncomputable section

def etaA : PowerSeries ℤ := (formalEuler 1 * formalEuler 2)^2
def etaB : PowerSeries ℤ := (formalEuler 5 * formalEuler 10)^2

theorem etaA_const : constantCoeff etaA = 1 := by
  simp [etaA, constantCoeff_formalEuler]

theorem etaB_const : constantCoeff etaB = 1 := by
  simp [etaB, constantCoeff_formalEuler]

theorem etaAB_unit : IsUnit (etaA * etaB) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [etaA_const, etaB_const])

def integralX : PowerSeries ℤ :=
  (etaA^2 + 6*X*(etaA*etaB) + 25*X^2*etaB^2) * (↑(etaAB_unit.unit⁻¹) : PowerSeries ℤ)

theorem integralX_cleared :
    integralX * (etaA * etaB) = etaA^2 + 6*X*(etaA*etaB) + 25*X^2*etaB^2 := by
  unfold integralX
  rw [mul_assoc, show (↑(etaAB_unit.unit⁻¹) : PowerSeries ℤ) * (etaA*etaB) = 1 from
    etaAB_unit.unit.inv_val, mul_one]

theorem constantCoeff_integralX : constantCoeff integralX = 1 := by
  have he := congrArg (constantCoeff (R := ℤ)) integralX_cleared
  simpa [etaA_const, etaB_const] using he

end
end Q494.Eta.XCert
