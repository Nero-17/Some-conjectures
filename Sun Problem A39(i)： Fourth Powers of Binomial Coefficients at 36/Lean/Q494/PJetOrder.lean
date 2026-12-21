import Q494.PJetSum
import Q494.PCert

namespace Q494
open Polynomial

noncomputable def jetBinomial (x : ℚ[X]) : ℕ → ℚ[X]
  | 0 => 1
  | j+1 => (x-j) * jetBinomial x j * C (((j : ℚ)+1)⁻¹)

theorem jetBinomial_eval (x : ℚ[X]) (z : FJet) (j : ℕ) :
    aeval z (jetBinomial x j) = jetChoose (aeval z x) j := by
  induction j with
  | zero => simp [jetBinomial, jetChoose]
  | succ j ih =>
    rw [jetBinomial, map_mul, map_mul, map_sub, map_natCast, ih, aeval_C, jetChoose]

theorem jetBinomial_factor (x : ℚ[X]) (m j : ℕ) (h : m < j) :
    x - (m : ℚ[X]) ∣ jetBinomial x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [jetBinomial]
    apply dvd_mul_of_dvd_left
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | e
    · subst j
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih e) _

/-- Covers every excess index in each of the three rows, with shift 0, 1 or 2. -/
theorem jet_excess_order_four (N r j : ℕ) (hr : r ≤ N) (hj : N-r < j) :
    (X - C (N : ℚ))^4 ∣ jetBinomial (X - (r : ℚ[X])) j ^ 4 := by
  have h := jetBinomial_factor (X - (r : ℚ[X])) (N-r) j hj
  rw [sub_sub, ← Nat.cast_add, Nat.add_sub_of_le hr] at h
  rw [map_natCast]
  exact pow_dvd_pow_of_dvd h 4

theorem jet_boundary_order_four (N : ℕ) :
    (X - C (N : ℚ))^4 ∣
      (((N : ℚ[X])+1) * jetBinomial X (N+1))^4 * franelP X (X-(N : ℚ[X])-1) := by
  rw [map_natCast]
  exact dvd_mul_of_dvd_left
    (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right
      (jetBinomial_factor X N (N+1) (Nat.lt_succ_self N)) _) 4) _

theorem jet_denominator_nonzero (N : ℕ) (hn : 2 ≤ N) :
    eval (N : ℚ) ((X : ℚ[X])^4 * (X-1)^3) ≠ 0 := by
  have h : (1 : ℚ) < N := by exact_mod_cast (show 1 < N by omega)
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
  exact mul_ne_zero (pow_ne_zero _ (by linarith)) (pow_ne_zero _ (by linarith))

end Q494
