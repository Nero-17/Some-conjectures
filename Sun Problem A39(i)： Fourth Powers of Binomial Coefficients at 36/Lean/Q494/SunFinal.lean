import Q494.SunActual56
import Q494.Transfer56Join

namespace Q494
open Eta Modular

theorem sun_a39_i {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) :
    (∀ p : ℕ, p.Prime → 5 < p → SunUnweighted p) ∧
    (∀ p : ℕ, p.Prime → Odd p → SunWeighted p) ∧
    (∀ n : ℕ, 0 < n → (n : ℤ) ∣ V n) := by
  apply sun_from_coefficients h
  intro e a he
  exact transfer56_join a he h

theorem sun_a39_i_unweighted {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) :
    ∀ p : ℕ, p.Prime → 5 < p → SunUnweighted p :=
  (sun_a39_i h).1

theorem sun_a39_i_weighted {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) :
    ∀ p : ℕ, p.Prime → Odd p → SunWeighted p :=
  (sun_a39_i h).2.1

#check sun_a39_i
#print axioms sun_a39_i
#print axioms sun_a39_i_unweighted
#print axioms sun_a39_i_weighted
#print axioms V_divisible
end Q494
