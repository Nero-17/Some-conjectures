import Q494.DougallSpecial
import Q494.DougallProduct

namespace Q494
open Finset Polynomial

theorem dougall_positive_ext (a b : ℚ[X]) (he : ∀ x : ℚ, 0 < x → a.eval x = b.eval x) :
    a = b := by
  by_contra h
  have hne : a-b ≠ 0 := sub_ne_zero.mpr h
  have hs : Set.Ioi (0 : ℚ) ⊆ (↑(a-b).roots.toFinset : Set ℚ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    change (a-b).eval x = 0
    rw [eval_sub, he x hx, sub_self]
  obtain ⟨u, hu⟩ := (a-b).roots.toFinset.finite_toSet.bddAbove
  have hpos : max u 0 + 1 ∈ Set.Ioi (0 : ℚ) := by
    exact lt_of_le_of_lt (le_max_right u 0) (lt_add_one _)
  exact (not_le_of_gt (lt_of_le_of_lt (le_max_left u 0) (lt_add_one _))) (hu (hs hpos))

theorem dougall_cleared_of_five_four (hd : DougallFiveFour) : DougallCleared := by
  intro n
  apply dougall_positive_ext
  intro x hx
  exact dougall_product n x hx (dougall_special hd n x hx)

theorem paule_schneider_of_five_four (hd : DougallFiveFour) : PauleSchneider :=
  paule_schneider_of_dougall (dougall_cleared_of_five_four hd)

end Q494
