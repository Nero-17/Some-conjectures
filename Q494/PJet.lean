import Mathlib

namespace Q494

abbrev FJet := TrivSqZeroExt ℚ ℚ

def jetX (n : ℕ) : FJet := ⟨n, 1⟩

noncomputable def jetChoose (x : FJet) : ℕ → FJet
  | 0 => 1
  | j+1 => (x-j)*jetChoose x j * algebraMap ℚ FJet (((j : ℚ)+1)⁻¹)

theorem jet_step (x : FJet) (j : ℕ) :
    ((j : FJet)+1)*jetChoose x (j+1) = (x-j)*jetChoose x j := by
  have hinv : ((j : FJet)+1) * algebraMap ℚ FJet (((j : ℚ)+1)⁻¹) = 1 := by
    have h := congrArg (algebraMap ℚ FJet)
      (mul_inv_cancel₀ (show (j : ℚ)+1 ≠ 0 by positivity))
    simpa only [map_mul, map_add, map_natCast, map_one] using h
  rw [jetChoose, mul_left_comm, hinv, mul_one]

theorem jet_down (x : FJet) (j : ℕ) :
    x*jetChoose (x-1) j = (x-j)*jetChoose x j := by
  induction j with
  | zero => simp [jetChoose]
  | succ j ih =>
    simp only [jetChoose, Nat.cast_succ]
    linear_combination ((x-1-j) * algebraMap ℚ FJet (((j : ℚ)+1)⁻¹)) * ih

theorem jetX_succ (n : ℕ) : jetX (n+1) = jetX n + 1 := by
  ext <;> simp [jetX]

end Q494
