import RequestProject.PNT

/-! One-based indexing, closed upper endpoints and signed adjacent counts. -/

noncomputable section

namespace Sun

def pn (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

theorem pn_prime (n : ℕ) : (pn n).Prime :=
  Nat.prime_nth_prime (n - 1)

theorem pn_ge (n : ℕ) : n + 1 ≤ pn n := by
  unfold pn
  exact le_trans (by omega) (Nat.add_two_le_nth_prime (n - 1))

theorem primeCounting_pn {n : ℕ} (hn : 1 ≤ n) : Nat.primeCounting (pn n) = n := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) = n
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOf_prime]
  omega

theorem pn_eq_of_prime_count {n p : ℕ} (hp : p.Prime) (hc : Nat.primeCounting p = n) :
    pn n = p := by
  change Nat.count Nat.Prime (p + 1) = n at hc
  rw [Nat.count_succ, if_pos hp] at hc
  unfold pn
  rw [← hc, Nat.add_sub_cancel, Nat.nth_count hp]

def topX (n : ℕ) : ℝ := (pn n : ℝ) + 2 * n

def allowed (n : ℕ) : Finset ℕ :=
  (Finset.range (pn n + 1)).filter Nat.Prime

theorem mem_allowed {n p : ℕ} : p ∈ allowed n ↔ p.Prime ∧ p ≤ pn n := by
  simp only [allowed, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]

theorem pn_mem_allowed (n : ℕ) : pn n ∈ allowed n :=
  mem_allowed.mpr ⟨pn_prime n, le_rfl⟩

theorem allowed_nonempty (n : ℕ) : (allowed n).Nonempty :=
  ⟨pn n, pn_mem_allowed n⟩

def excessInt (n p : ℕ) : ℤ :=
  ((Nat.primeCounting (p + n) : ℤ) - Nat.primeCounting p) -
  ((Nat.primeCounting (p + 2 * n) : ℤ) - Nat.primeCounting (p + n))

def excess (n p : ℕ) : ℝ :=
  2 * (Nat.primeCounting (p + n) : ℝ) - (Nat.primeCounting p : ℝ) -
    (Nat.primeCounting (p + 2 * n) : ℝ)

theorem cast_excessInt (n p : ℕ) : (excessInt n p : ℝ) = excess n p := by
  unfold excessInt excess
  push_cast
  ring

def minimum (n : ℕ) : ℝ :=
  ((allowed n).image (excess n)).min' ((allowed_nonempty n).image _)

theorem minimum_le {n p : ℕ} (hp : p ∈ allowed n) : minimum n ≤ excess n p :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

theorem le_minimum {n : ℕ} {b : ℝ} (h : ∀ p ∈ allowed n, b ≤ excess n p) :
    b ≤ minimum n := by
  unfold minimum
  apply Finset.le_min'
  intro a ha
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  exact h p hp

theorem minimum_attained (n : ℕ) : ∃ p ∈ allowed n, excess n p = minimum n :=
  Finset.mem_image.mp (Finset.min'_mem _ ((allowed_nonempty n).image (excess n)))

def minimumInt (n : ℕ) : ℤ :=
  ((allowed n).image (excessInt n)).min' ((allowed_nonempty n).image _)

theorem cast_minimumInt (n : ℕ) : (minimumInt n : ℝ) = minimum n := by
  apply le_antisymm
  · apply le_minimum
    intro p hp
    rw [← cast_excessInt]
    have h : minimumInt n ≤ excessInt n p :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    exact_mod_cast h
  · have hmem : minimumInt n ∈ (allowed n).image (excessInt n) :=
      Finset.min'_mem _ _
    obtain ⟨p, hp, h⟩ := Finset.mem_image.mp hmem
    rw [← h, cast_excessInt]
    exact minimum_le hp

def Progression (n p : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ Nat.primeCounting (p + n) = Nat.primeCounting p + d ∧
    Nat.primeCounting (p + 2 * n) = Nat.primeCounting (p + n) + d

theorem Progression.excess_eq_zero {n p : ℕ} (h : Progression n p) : excess n p = 0 := by
  obtain ⟨d, _, h₁, h₂⟩ := h
  unfold excess
  rw [h₂, h₁]
  push_cast
  ring

end Sun
