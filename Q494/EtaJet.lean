import Mathlib

namespace Q494.Eta

/- The three coefficients in increasing order, after removing the
   initial powers of q from the eta factors. -/
abbrev Jet := ℂ × ℂ × ℂ

def jetMul (a b : Jet) : Jet :=
  (a.1 * b.1, a.1 * b.2.1 + a.2.1 * b.1,
    a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

def jetFactor (n : ℕ) : Jet :=
  (1, if n = 1 then -1 else 0, if n = 2 then -1 else 0)

def eulerJet (m : ℕ) : ℕ → Jet
  | 0 => (1, 0, 0)
  | n + 1 => jetMul (eulerJet m n) (jetFactor (m * (n + 1)))

theorem eulerJet_stable {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    eulerJet m n = eulerJet m 2 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h : 3 ≤ m * (n + 1) := by
      calc
        3 ≤ 1 * (n + 1) := by omega
        _ ≤ m * (n + 1) := Nat.mul_le_mul_right _ hm
    rw [eulerJet, ih]
    simp [jetFactor, show m * (n + 1) ≠ 1 by omega,
      show m * (n + 1) ≠ 2 by omega, jetMul]

theorem eta_quotient_jets {n : ℕ} (hn : 2 ≤ n) (h u : Jet)
    (hh : jetMul h (jetMul (eulerJet 2 n)
      (jetMul (jetMul (eulerJet 10 n) (eulerJet 10 n)) (eulerJet 10 n))) =
      jetMul (jetMul (jetMul (eulerJet 1 n) (eulerJet 1 n)) (eulerJet 1 n))
        (eulerJet 5 n))
    (hu : jetMul u (jetMul (jetMul (eulerJet 5 n) (eulerJet 10 n))
      (jetMul (eulerJet 5 n) (eulerJet 10 n))) =
      jetMul (jetMul (eulerJet 1 n) (eulerJet 2 n))
        (jetMul (eulerJet 1 n) (eulerJet 2 n))) :
    h = (1, -3, 1) ∧ u = (1, -2, -3) := by
  have e1 : eulerJet 1 n = (1, -1, -1) := by
    rw [eulerJet_stable (m := 1) (by decide) hn]
    norm_num [eulerJet, jetMul, jetFactor]
  have e2 : eulerJet 2 n = (1, 0, -1) := by
    rw [eulerJet_stable (m := 2) (by decide) hn]
    norm_num [eulerJet, jetMul, jetFactor]
  have e5 : eulerJet 5 n = (1, 0, 0) := by
    rw [eulerJet_stable (m := 5) (by decide) hn]
    norm_num [eulerJet, jetMul, jetFactor]
  have e10 : eulerJet 10 n = (1, 0, 0) := by
    rw [eulerJet_stable (m := 10) (by decide) hn]
    norm_num [eulerJet, jetMul, jetFactor]
  obtain ⟨h₀, h₁, h₂⟩ := h
  obtain ⟨u₀, u₁, u₂⟩ := u
  norm_num [e1, e2, e5, e10, jetMul] at hh hu
  rcases hh with ⟨rfl, rfl, h₂eq⟩
  have h₂one : h₂ = 1 := by linear_combination h₂eq
  norm_num [h₂one, hu]

theorem eta_parameters {h u : Jet} (b c : ℂ)
    (hh : h = (1, -3, 1)) (hu : u = (1, -2, -3))
    (he : jetMul u (h.1, h.2.1 + c, h.2.2) =
      jetMul h (h.1, h.2.1 + b, h.2.2)) :
    b = 5 ∧ c = 4 := by
  norm_num [hh, hu, jetMul] at he
  constructor
  · linear_combination 2 * he.1 + he.2
  · linear_combination 3 * he.1 + he.2

end Q494.Eta

