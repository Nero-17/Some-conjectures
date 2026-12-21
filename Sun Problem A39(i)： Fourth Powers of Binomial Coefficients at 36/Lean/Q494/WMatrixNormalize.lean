import Q494.PJetRec
import Q494.WMatrixRed

namespace Q494

def WMLogRec (g : ℕ → ℚ) : Prop :=
  g 0 = 0 ∧ g 1 = 4 ∧ ∀ n : ℕ,
    ((n : ℚ)+2)^3 * g (n+2) + 3*((n : ℚ)+2)^2 * franelFourth (n+2) -
      2*(2*((n : ℚ)+2)-1)*(3*((n : ℚ)+2)^2-3*((n : ℚ)+2)+1) * g (n+1) -
      2*(18*((n : ℚ)+2)^2-18*((n : ℚ)+2)+5) * franelFourth (n+1) -
      4*((n : ℚ)+1)*(4*((n : ℚ)+2)-5)*(4*((n : ℚ)+2)-3)*g n -
      4*(48*((n : ℚ)+2)^2-96*((n : ℚ)+2)+47)*franelFourth n = 0

theorem wm_log_unique {g : ℕ → ℚ} (hg : WMLogRec g) : g = franelG := by
  obtain ⟨h0, h1, hr⟩ := hg
  have h : ∀ n : ℕ, g n = franelG n ∧ g (n+1) = franelG (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [h0]
        simp [franelG]
      · change g 1 = franelG 1
        rw [h1]
        norm_num [franelG, harmonic, Finset.sum_range_succ]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change g (n+2) = franelG (n+2)
      have hn := hr n
      rw [ih.1, ih.2] at hn
      apply mul_left_cancel₀ (show ((n : ℚ)+2)^3 ≠ 0 by positivity)
      linear_combination hn - franelG_recurrence n
  exact funext fun n => (h n).1

end Q494
