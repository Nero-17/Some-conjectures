import Mathlib
import Q494.Defs

namespace Q494

def Congruent (m a b : ℤ) : Prop := m ∣ a - b

theorem inert_bracket
    {p : ℕ}
    {A thetaB B4 chi : ℤ}
    (hA : (p : ℤ)^2 ∣ A)
    (hB4 : (p : ℤ) ∣ B4)
    (hThetaB : (p : ℤ) ∣ thetaB - (-chi)) :
    Congruent (p : ℤ) (A + thetaB + B4) (-chi) := by
  unfold Congruent
  have hp_dvd_p2 : (p : ℤ) ∣ (p : ℤ)^2 := by
    refine ⟨p, ?_⟩
    ring
  have hA' : (p : ℤ) ∣ A := dvd_trans hp_dvd_p2 hA
  have hsum : (p : ℤ) ∣ A + (thetaB - (-chi)) + B4 :=
    dvd_add (dvd_add hA' hThetaB) hB4
  convert hsum using 1 <;> ring

theorem inert_bracket_p19 :
    Congruent 19 (361 + 1 + 19) 1 := by
  apply inert_bracket (p := 19) (chi := -1)
  · norm_num
  · norm_num
  · norm_num

end Q494

