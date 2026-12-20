import Q494.Theta24Analytic
import Q494.EtaEulerHolomorphic

noncomputable section
namespace Q494
open Eta

def thetaEuler (m : ℕ) (hm : 0 < m) : thetaAnalytic :=
  ⟨fun q => etaEuler q m, etaEuler_analyticAt_zero hm⟩

def thetaA : thetaAnalytic := (thetaEuler 1 (by decide) * thetaEuler 2 (by decide))^2
def thetaB : thetaAnalytic := (thetaEuler 5 (by decide) * thetaEuler 10 (by decide))^2

theorem thetaA_val (q : ℂ) :
    thetaA.val q = (etaEuler q 1 * etaEuler q 2)^2 := rfl

theorem thetaB_val (q : ℂ) :
    thetaB.val q = (etaEuler q 5 * etaEuler q 10)^2 := rfl

theorem thetaEuler_zero (m : ℕ) (hm : 0 < m) : (thetaEuler m hm).val 0 = 1 := by
  change etaEuler 0 m = 1
  have hz (i : ℕ) : (1 : ℂ) - 0 ^ (m * (i+1)) = 1 := by
    rw [zero_pow (by positivity : m * (i+1) ≠ 0), sub_zero]
  simp [etaEuler, hz]

theorem thetaAB_zero : (thetaA * thetaB).val 0 = 1 := by
  change (((thetaEuler 1 _).val 0 * (thetaEuler 2 _).val 0)^2) *
    (((thetaEuler 5 _).val 0 * (thetaEuler 10 _).val 0)^2) = 1
  simp [thetaEuler_zero]

end Q494
