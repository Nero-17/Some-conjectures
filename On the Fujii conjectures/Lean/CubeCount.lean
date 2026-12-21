import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace FujiiPaper

private def cubeResidue (r : ℕ) : Bool :=
  [7, 11, 19, 23, 31, 43, 47, 59].contains r

private def cubePrefix : ℕ → ℕ
  | 0 => 0
  | r + 1 => cubePrefix r + (if cubeResidue (r+1) then 1 else 0)

private def cubeEnvelope (n : ℕ) := 8 * (n / 60) + cubePrefix (n % 60)

private theorem cubeEnvelope_step (n : ℕ) :
    cubeEnvelope (n+1) = cubeEnvelope n + (if cubeResidue ((n+1)%60) then 1 else 0) := by
  by_cases h : n % 60 = 59
  · have hm : (n+1)%60 = 0 := by omega
    have hd : (n+1)/60 = n/60+1 := by omega
    simp [cubeEnvelope, h, hm, hd, Nat.mul_add, cubePrefix, cubeResidue]
  · have hm : (n+1)%60 = n%60+1 := by omega
    have hd : (n+1)/60 = n/60 := by omega
    simp [cubeEnvelope, hm, hd, cubePrefix, Nat.add_assoc]

private theorem cubeResidue_of_prime {p : ℕ} (hp : p.Prime) (hm : p%4=3) (hne : p≠3) :
    cubeResidue (p%60) = true := by
  have h3 : ¬ 3 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have h5 : ¬ 5 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have test : ∀ r : Fin 60, (r:ℕ)%4=3 → ¬3 ∣ (r:ℕ) → ¬5 ∣ (r:ℕ) →
      cubeResidue r.val = true := by decide
  apply test ⟨p%60, Nat.mod_lt _ (by decide)⟩
  · simpa [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 60)] using hm
  · change ¬3 ∣ p%60
    rwa [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd p (by decide : 3 ∣ 60), ← Nat.dvd_iff_mod_eq_zero]
  · change ¬5 ∣ p%60
    rwa [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd p (by decide : 5 ∣ 60), ← Nat.dvd_iff_mod_eq_zero]

/-- Shanks's race: the elementary counting bound for the negative prime cubes
in Lemma 2.1. The count includes the exceptional prime 3. -/
theorem three_mod_four_prime_count (n : ℕ) :
    15 * ((Finset.range (n+1)).filter (fun p => p.Prime ∧ p%4=3)).card ≤ 2*n+30 := by
  have bound (m : ℕ) : ((Finset.range (m+1)).filter (fun p => p.Prime ∧ p%4=3)).card
      ≤ cubeEnvelope m + (if 3 ≤ m then 1 else 0) := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert, cubeEnvelope_step]
      by_cases hp : (m+1).Prime ∧ (m+1)%4=3
      · simp only [if_pos hp]
        rw [Finset.card_insert_of_notMem (by simp)]
        by_cases hz : m+1=3
        · have : m=2 := by omega
          subst m
          decide
        · rw [if_pos (cubeResidue_of_prime hp.1 hp.2 hz)]
          split_ifs at * <;> omega
      · simp only [if_neg hp]
        split_ifs at * <;> omega
  have hprefix : ∀ r : Fin 60, 15 * (cubePrefix r.val + 1) ≤ 2*r.val+30 := by decide
  have hr := hprefix ⟨n%60, Nat.mod_lt _ (by decide)⟩
  dsimp only at hr
  have hc := bound n
  unfold cubeEnvelope at hc
  split_ifs at hc <;> omega

end FujiiPaper
