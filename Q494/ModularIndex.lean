import Mathlib

namespace Q494.Modular

variable {R : Type*} {p : ℕ} [Fact p.Prime]

@[to_additive sum_zmod_range]
theorem prod_zmod_range [CommMonoid R] (f : ℕ → R) :
    (∏ j : ZMod p, f j.val) = ∏ i ∈ Finset.range p, f i := by
  refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.mpr j.val_lt
  · intro i _ j _ h
    change i.val = j.val at h
    rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, h]
  · intro i hi
    refine ⟨(i : ZMod p), Finset.mem_univ _, ?_⟩
    change (i : ZMod p).val = i
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  · intros
    rfl

end Q494.Modular
