import SunDefs
import SieveLower
import SieveReadings

namespace Sun

theorem pn_600000 : pn 600000 = 8960453 :=
  pn_eq_of_prime_count Sieve.endpoint_prime Sieve.endpoint_count

theorem star_allowed : 7549211 ∈ allowed 600000 := by
  apply mem_allowed.mpr
  rw [pn_600000]
  exact ⟨Sieve.p_star, by decide⟩

private theorem adjacent_lower (a b c : ℕ) (h : a + c + 5 ≤ 2 * b) :
    (5 : ℤ) ≤ ((b : ℤ) - a) - ((c : ℤ) - b) := by
  omega

theorem excessInt_600000_ge (p : ℕ) (hp : p ∈ allowed 600000) :
    5 ≤ excessInt 600000 p := by
  obtain ⟨hprime, hle⟩ := mem_allowed.mp hp
  rw [pn_600000] at hle
  exact adjacent_lower _ _ _ (Sieve.all_ge p hprime hle)

theorem excessInt_star : excessInt 600000 7549211 = 5 := by
  change ((Nat.primeCounting 8149211 : ℤ) - Nat.primeCounting 7549211) -
    ((Nat.primeCounting 8749211 : ℤ) - Nat.primeCounting 8149211) = 5
  rw [Sieve.counts_star.1, Sieve.counts_star.2.1, Sieve.counts_star.2.2]
  decide

theorem excess_600000_ge (p : ℕ) (hp : p ∈ allowed 600000) :
    5 ≤ excess 600000 p := by
  rw [← cast_excessInt]
  exact_mod_cast excessInt_600000_ge p hp

theorem excess_star : excess 600000 7549211 = 5 := by
  rw [← cast_excessInt, excessInt_star]
  norm_num

theorem minimum_600000 : minimum 600000 = 5 :=
  le_antisymm ((minimum_le star_allowed).trans_eq excess_star)
    (le_minimum excess_600000_ge)

theorem minimumInt_600000 : minimumInt 600000 = 5 := by
  have h := (cast_minimumInt 600000).trans minimum_600000
  exact_mod_cast h

theorem no_progression_600000 (p : ℕ) (hp : p ∈ allowed 600000) :
    ¬ Progression 600000 p := by
  intro h
  have hle := excess_600000_ge p hp
  rw [h.excess_eq_zero] at hle
  norm_num at hle

theorem counterexample_600000 :
    ¬ ∃ p ∈ allowed 600000, Progression 600000 p := by
  rintro ⟨p, hp, h⟩
  exact no_progression_600000 p hp h

theorem sieve_endpoint (p : ℕ) (hp : p ∈ allowed 600000) :
    p + 2 * 600000 ≤ Sieve.limit := by
  have h := (mem_allowed.mp hp).2
  rw [pn_600000] at h
  exact Nat.add_le_add_right h (2 * 600000)

theorem star_differences :
    Nat.primeCounting 8149211 - Nat.primeCounting 7549211 = 37721 ∧
    Nat.primeCounting 8749211 - Nat.primeCounting 8149211 = 37716 := by
  rw [Sieve.counts_star.1, Sieve.counts_star.2.1, Sieve.counts_star.2.2]
  decide

end Sun


