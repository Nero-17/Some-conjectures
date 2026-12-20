import SunDefs

/-! Real starting points and the introductory progression for n = 6. -/

noncomputable section

namespace Sun

def piReal (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

def excessReal (n : ℕ) (x : ℝ) : ℝ :=
  (piReal (x + n) - piReal x) - (piReal (x + 2 * n) - piReal (x + n))

@[simp] theorem piReal_natCast (p : ℕ) : piReal p = Nat.primeCounting p := by
  simp [piReal]

theorem excessReal_natCast (n p : ℕ) : excessReal n p = excess n p := by
  have h₁ : (p : ℝ) + n = ((p + n : ℕ) : ℝ) := by simp
  have h₂ : (p : ℝ) + 2 * n = ((p + 2 * n : ℕ) : ℝ) := by simp
  simp only [excessReal, excess, h₁, h₂, piReal_natCast]
  ring

theorem example_six_counts : Nat.primeCounting 5 = 3 ∧
    Nat.primeCounting 11 = 5 ∧ Nat.primeCounting 17 = 7 := by
  decide +kernel

theorem example_six : 5 ∈ allowed 6 ∧ Progression 6 5 := by
  obtain ⟨h₁, h₂, h₃⟩ := example_six_counts
  refine ⟨mem_allowed.mpr ⟨by decide, le_trans (by decide) (pn_ge 6)⟩, 2, by decide, ?_, ?_⟩
  · change Nat.primeCounting 11 = Nat.primeCounting 5 + 2
    rw [h₂, h₁]
  · change Nat.primeCounting 17 = Nat.primeCounting 11 + 2
    rw [h₃, h₂]

end Sun
