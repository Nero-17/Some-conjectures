import Q494.SunFricke
import Q494.SunDelta
import Q494.SunTwoPower

namespace Q494.Modular
open Q494.Eta

theorem sunU_two (z : ℂ) (hz : 0 < z.im) : sunU (fracAct sunTwo z) = sunU z :=
  sunU_two_of_power (sunU_two_pow sun_delta) z hz

theorem sun_actual_invariant {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : Eta.RouseWebb ModularForm.eta ord)
    {g χ : ℤ} (hl : cmLabel g χ) {W : IntMat} (hw : InW10 g W)
    (z : ℂ) (hz : 0 < z.im) : Eta.actualX (fracAct W z) = Eta.actualX z := by
  change xOfU (sunU (fracAct W z)) = xOfU (sunU z)
  rcases (sunU_labels h sunU_two sunU_ten hl hw).2 with ⟨_,he⟩ | ⟨_,he⟩
  · rw [he z hz]
  · rw [he z hz,x_invariant]

theorem sun_actual_signs {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : Eta.RouseWebb ModularForm.eta ord)
    {g χ : ℤ} (hl : cmLabel g χ) {W : IntMat} (hw : InW10 g W)
    (z : ℂ) (hz : 0 < z.im) :
    sunT sunU (fracAct W z) = sunT sunU z ∧
    slashTwo (sunTheta sunU) W z = (χ : ℂ)*sunTheta sunU z ∧
    slashTwo (sunH sunU) W z = (χ : ℂ)*sunH sunU z := by
  obtain ⟨hd,he⟩ := sunU_labels h sunU_two sunU_ten hl hw
  exact sunU_action W z hd hz χ he

theorem sun_actual_cm_sign {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : Eta.RouseWebb ModularForm.eta ord)
    {p : ℕ} (hp : 0 < p) : cmSignLaw p (sunH sunU) :=
  sun_cm_sign h sunU_two sunU_ten hp

end Q494.Modular

