import Q494.Defs

namespace Q494
open Finset
variable {R : Type*} [CommRing R]

theorem choose_four_reverse (n : ℕ) (f : ℕ → R) :
    (∑ l ∈ range (n+1), (n.choose l : R)^4 * f l) =
    ∑ l ∈ range (n+1), (n.choose l : R)^4 * f (n-l) := by
  refine sum_bij (fun l _ => n-l) ?_ ?_ ?_ ?_
  · intro l _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n l))
  · intro i hi j hj e
    change n-i = n-j at e
    simp only [mem_range] at hi hj
    omega
  · intro l hl
    simp only [mem_range] at hl
    exact ⟨n-l, mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n l)),
      Nat.sub_sub_self (Nat.lt_succ_iff.mp hl)⟩
  · intro l hl
    simp only [mem_range] at hl
    rw [Nat.choose_symm (show l ≤ n by omega), Nat.sub_sub_self (show l ≤ n by omega)]

theorem dougall_symmetrize (n : ℕ) (H : ℕ → R) :
    (∑ l ∈ range (n+1), (n.choose l : R)^4 *
      (1 + ((n : R)-2*l)*(H n-H (n-l)+3*H l))) =
    ∑ l ∈ range (n+1), (n.choose l : R)^4 *
      (1 + 4*((n : R)-2*l)*(H n-H (n-l))) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  refine sum_involution (fun l _ => n-l) ?_ ?_ ?_ ?_
  · intro l hl
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [Nat.choose_symm hl', Nat.sub_sub_self hl', Nat.cast_sub hl']
    ring
  · intro l hl hne e
    simp only at e
    have hn : n = l+l := by
      simp only [mem_range] at hl
      omega
    apply hne
    rw [hn, Nat.cast_add]
    ring
  · intro l _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n l))
  · intro l hl
    exact Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hl))

end Q494
