import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Finite cap certificate from the supplement to *On the Fujii conjectures*.
The induction interprets an integer scan and interpolates on real scales. -/
namespace FujiiPaper.Sieve

/-- Contribution to the signed prime count, with 3 and 5 reserved separately. -/
def sign (n : ℕ) : ℤ :=
  if 7 ≤ n ∧ n.Prime then (if n % 4 = 1 then 1 else -1) else 0

def totals (n : ℕ) : ℤ × ℤ :=
  (∑ p ∈ Finset.range n, sign p, ∑ p ∈ Finset.range n, sign p * (p : ℤ)^21)

private theorem totals_next (n : ℕ) :
    totals (n+1) = ((totals n).1 + sign n, (totals n).2 + sign n * (n : ℤ)^21) := by
  simp [totals, Finset.sum_range_succ]

/-- Check the two endpoints of each unit interval with a running signed
count and signed power sum. The left inequality is weak to include n=7. -/
def scan : ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, _, _ => true
  | k+1, n, count, moment =>
    let count' := count + sign n
    let moment' := moment + sign n * (n : ℤ)^21
    if count' * (n : ℤ)^21 ≤ moment' ∧ count' * ((n+1 : ℕ) : ℤ)^21 < moment' then
      scan k (n+1) count' moment'
    else false

theorem scan_sound (k n : ℕ)
    (h : scan k n (totals n).1 (totals n).2 = true) :
    ∀ j, n ≤ j → j < n+k →
      (totals (j+1)).1 * (j : ℤ)^21 ≤ (totals (j+1)).2 ∧
      (totals (j+1)).1 * ((j+1 : ℕ) : ℤ)^21 < (totals (j+1)).2 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [scan] at h
    split at h
    next hends =>
      intro j hj hjk
      rcases eq_or_lt_of_le hj with rfl | hj
      · simpa only [totals_next] using hends
      · apply ih (n+1) _ j (by omega) (by omega)
        simpa only [totals_next] using h
    next => contradiction

/- The entire scan is executed on build. Its result is kept separate from
the proof environment. -/
#guard scan 2199993 7 0 0

/-- For n < X ≤ n+1 the normalized truncated sum B₂₁(X) is negative.
After multiplying by X²¹ its numerator is count·X²¹ − moment. -/
theorem cap_negative_of_scan {limit : ℕ} (certificate : scan (limit-7) 7 0 0 = true)
    (n : ℕ) (hn : 7 ≤ n) (hmax : n < limit)
    (X : ℝ) (hX : (n : ℝ) < X) (hX' : X ≤ (n+1 : ℕ)) :
    (∑ p ∈ Finset.range (n+1), (sign p : ℝ) * (1 - (p / X)^21)) < 0 := by
  have init : totals 7 = (0,0) := by decide
  have cert : scan (limit-7) 7 (totals 7).1 (totals 7).2 = true := by
    simpa [init] using certificate
  obtain ⟨hl, hr⟩ := scan_sound (limit-7) 7 cert n hn (by omega)
  have left : ((totals (n+1)).1 : ℝ) * (n : ℝ)^21 ≤ ((totals (n+1)).2 : ℝ) := by
    exact_mod_cast hl
  have right : ((totals (n+1)).1 : ℝ) * ((n+1 : ℕ) : ℝ)^21 < ((totals (n+1)).2 : ℝ) := by
    exact_mod_cast hr
  have hxpos : 0 < X := lt_of_le_of_lt (Nat.cast_nonneg n) hX
  have hnum : ((totals (n+1)).1 : ℝ) * X^21 < ((totals (n+1)).2 : ℝ) := by
    by_cases hc : 0 ≤ ((totals (n+1)).1 : ℝ)
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxpos.le hX' 21) hc) right
    · exact lt_of_lt_of_le (mul_lt_mul_of_neg_left
        (pow_lt_pow_left₀ hX (Nat.cast_nonneg n) (by decide : 21 ≠ 0)) (lt_of_not_ge hc)) left
  have eqsum : (∑ p ∈ Finset.range (n+1), (sign p : ℝ) * (1 - (p / X)^21)) =
      ((totals (n+1)).1 : ℝ) - ((totals (n+1)).2 : ℝ) / X^21 := by
    simp only [totals, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      div_pow, mul_sub, mul_one, ← mul_div_assoc, Finset.sum_sub_distrib, Finset.sum_div]
  rw [eqsum, sub_neg, lt_div_iff₀ (pow_pos hxpos 21)]
  exact hnum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem initial_certificate : scan 1000 7 0 0 = true := by decide +kernel

theorem initial_cap_negative (n : ℕ) (hn : 7 ≤ n) (hmax : n < 1007)
    (X : ℝ) (hX : (n : ℝ) < X) (hX' : X ≤ (n+1 : ℕ)) :
    (∑ p ∈ Finset.range (n+1), (sign p : ℝ) * (1 - (p / X)^21)) < 0 :=
  cap_negative_of_scan (limit := 1007) initial_certificate n hn hmax X hX hX'

end FujiiPaper.Sieve
