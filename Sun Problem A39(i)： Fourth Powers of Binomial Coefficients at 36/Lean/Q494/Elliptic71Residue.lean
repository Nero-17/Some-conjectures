import Mathlib

namespace Q494

theorem elliptic71_residue (c d : ℤ) (h : 10 ∣ c^2 + d^2) :
    10 ∣ c - 3*d ∨ 10 ∣ c + 3*d := by
  have hmod : ∀ x y : ZMod 10, x^2 + y^2 = 0 →
      x - 3*y = 0 ∨ x + 3*y = 0 := by decide
  have hz : ((↑(c^2 + d^2 : ℤ) : ZMod 10)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mpr h
  push_cast at hz
  rcases hmod c d hz with hm | hm
  · left
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mp
    push_cast
    exact hm
  · right
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mp
    push_cast
    exact hm

end Q494
