import Q494.PJet
import Q494.PChoose

namespace Q494

private theorem jet_binom_step (n j : ℕ) :
    ((j : ℚ)+1)*(n.choose (j+1) : ℚ) = ((n : ℚ)-j)*(n.choose j : ℚ) := by
  have e := congrArg (fun z : ℤ => (z : ℚ)) (pChoose_step n j)
  push_cast at e
  exact e

theorem jetChoose_fst (n j : ℕ) :
    (jetChoose (jetX n) j).fst = (n.choose j : ℚ) := by
  induction j with
  | zero => simp [jetChoose]
  | succ j ih =>
    have e := congrArg TrivSqZeroExt.fst (jet_step (jetX n) j)
    apply mul_left_cancel₀ (show (j : ℚ)+1 ≠ 0 by positivity)
    rw [jet_binom_step, ← ih]
    simpa [jetX] using e

theorem jetChoose_snd (n j : ℕ) (h : j ≤ n) :
    (jetChoose (jetX n) j).snd =
      (n.choose j : ℚ)*(harmonic n - harmonic (n-j)) := by
  induction j with
  | zero => simp [jetChoose]
  | succ j ih =>
    have e := congrArg TrivSqZeroExt.snd (jet_step (jetX n) j)
    have eh : harmonic (n-j) = harmonic (n-(j+1)) + ((n : ℚ)-j)⁻¹ := by
      have he : n-j = n-(j+1)+1 := by omega
      have hc : ((n : ℚ)-j) = ((n-(j+1) : ℕ) : ℚ)+1 := by
        rw [← Nat.cast_sub (by omega : j ≤ n), he, Nat.cast_add, Nat.cast_one]
      rw [he, hc]
      simp [harmonic, Finset.sum_range_succ]
    have hz : (n : ℚ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ j by omega))
    have es : ((j : ℚ)+1)*(jetChoose (jetX n) (j+1)).snd =
        ((n : ℚ)-j)*(jetChoose (jetX n) j).snd + (n.choose j : ℚ) := by
      rw [← jetChoose_fst n j]
      simpa [jetX, smul_eq_mul, MulOpposite.smul_eq_mul_unop, add_comm, mul_comm] using e
    apply mul_left_cancel₀ (show (j : ℚ)+1 ≠ 0 by positivity)
    rw [es, ih (by omega), eh, ← mul_assoc ((j : ℚ)+1), jet_binom_step]
    field_simp
    <;> ring

end Q494
