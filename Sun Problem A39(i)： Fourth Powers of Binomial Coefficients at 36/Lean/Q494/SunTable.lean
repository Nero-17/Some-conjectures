import Q494.SunFinal
import Q494.Split64Unique
import Q494.T2Jacobi

namespace Q494
open Eta

theorem sun_table {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) (p : ℕ) (hp : p.Prime) (hlt : 5 < p) :
    (jacobiSym 2 p = 1 → jacobiSym (p : ℤ) 3 = 1 → jacobiSym (p : ℤ) 5 = 1 →
      (∃ x y : ℤ, (p : ℤ) = x^2 + 30*y^2) ∧
      ∀ x y : ℤ, (p : ℤ) = x^2 + 30*y^2 → (↑(p^2) : ℤ) ∣ U p - (4*x^2-2*(p : ℤ))) ∧
    (jacobiSym 2 p = -1 → jacobiSym (p : ℤ) 3 = 1 → jacobiSym (p : ℤ) 5 = -1 →
      (∃ x y : ℤ, (p : ℤ) = 3*x^2 + 10*y^2) ∧
      ∀ x y : ℤ, (p : ℤ) = 3*x^2 + 10*y^2 → (↑(p^2) : ℤ) ∣ U p - (12*x^2-2*(p : ℤ))) ∧
    (jacobiSym 2 p = 1 → jacobiSym (p : ℤ) 3 = -1 → jacobiSym (p : ℤ) 5 = -1 →
      (∃ x y : ℤ, (p : ℤ) = 2*x^2 + 15*y^2) ∧
      ∀ x y : ℤ, (p : ℤ) = 2*x^2 + 15*y^2 → (↑(p^2) : ℤ) ∣ U p - (8*x^2-2*(p : ℤ))) ∧
    (jacobiSym 2 p = -1 → jacobiSym (p : ℤ) 3 = -1 → jacobiSym (p : ℤ) 5 = 1 →
      (∃ x y : ℤ, (p : ℤ) = 5*x^2 + 6*y^2) ∧
      ∀ x y : ℤ, (p : ℤ) = 5*x^2 + 6*y^2 → (↑(p^2) : ℤ) ∣ U p - (2*(p : ℤ)-20*x^2)) ∧
    (jacobiSym (-30) p = -1 → (p : ℤ)^2 ∣ U p) := by
  have hs := sun_a39_i_unweighted h p hp hlt
  have ht : jacobiSym (-30) p * jacobiSym 2 p =
      jacobiSym (p : ℤ) 3 * jacobiSym (p : ℤ) 5 := by
    by_cases hl : 7 < p
    · rw [t2_jacobi_neg_thirty_two hp hl, show (15 : ℕ) = 3*5 by decide,
        jacobiSym.mul_right]
    · have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have : p = 7 := by omega
      subst p
      norm_num
  rcases hs with ⟨hn,hu⟩ | ⟨hn,hs⟩
  · rw [hn] at ht
    refine ⟨?_,?_,?_,?_,fun _ => hu⟩ <;> intro a b c <;> norm_num [a,b,c] at ht
  have all := hs.forall_repr hp hlt
  obtain ⟨x,y,hxy⟩ := hs
  refine ⟨?_,?_,?_,?_,by omega⟩
  · intro a b c
    refine ⟨⟨x,y,?_⟩,fun m n => (all m n).1⟩
    simp [a,b,c] at hxy
    exact hxy.1
  · intro a b c
    refine ⟨⟨x,y,?_⟩,fun m n => (all m n).2.1⟩
    simp [a,b,c] at hxy
    exact hxy.1
  · intro a b c
    refine ⟨⟨x,y,?_⟩,fun m n => (all m n).2.2.1⟩
    simp [a,b,c] at hxy
    exact hxy.1
  · intro a b c
    refine ⟨⟨x,y,?_⟩,fun m n => (all m n).2.2.2⟩
    simp [a,b,c] at hxy
    exact hxy.1

#print axioms sun_table
end Q494
