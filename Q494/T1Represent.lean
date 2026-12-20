import Q494.T1Reduction

namespace Q494

theorem four_forms_of_jacobi {p : ℕ} (hp : p.Prime)
    (hj : jacobiSym (-30) p = 1) :
    ∃ x y : ℤ, (p : ℤ) = x^2 + 30*y^2 ∨ (p : ℤ) = 2*x^2 + 15*y^2 ∨
      (p : ℤ) = 3*x^2 + 10*y^2 ∨ (p : ℤ) = 5*x^2 + 6*y^2 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  apply four_forms_of_dvd (b := (z.val : ℤ)) (by exact_mod_cast hp.pos)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast at hz ⊢
  rw [ZMod.natCast_zmod_val, pow_two, ← hz, neg_add_cancel]

end Q494
