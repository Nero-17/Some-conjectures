import Q494.Reflection
import Q494.ReflectRow

namespace Q494
open Finset

theorem U_jet_reflection (p : ℕ)
    (hu : ∀ i < p, 0 < i → IsUnit (i : ZMod (p^2)))
    (h36 : (36 : ZMod (p^2)) * (36 : ZMod (p^2))⁻¹ = 1) :
    (U p : ZMod (p^2)) = (36 : ZMod (p^2))^(p-1) *
      (franelJet (p^2) p 0 franelCoeff - (p : ZMod (p^2)) * franelJet (p^2) p 0 logCoeff) := by
  have hp : (p : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [U_reflection]
  push_cast
  unfold franelJet
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  have hpow : (36 : ZMod (p^2))^(p-1-n) =
      (36 : ZMod (p^2))^(p-1) * ((36 : ZMod (p^2))⁻¹)^n := by
    calc
      _ = (36 : ZMod (p^2))^(p-1-n) * ((36 : ZMod (p^2)) *
          (36 : ZMod (p^2))⁻¹)^n := by rw [h36, one_pow, mul_one]
      _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : n ≤ p-1)]
  unfold franelCoeff logCoeff
  simp only [pow_zero, one_mul, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [reflect_choose_symm, reflect_choose_four p n l hn' h (harmonicCoeff (p^2))
    (reflection_harmonic_step p hu) hu hp, hpow]
  ring

end Q494


