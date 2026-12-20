import Q494.Reflection
import Q494.ReflectRow
import Q494.ReflectOuter
import Q494.HarmonicPair

namespace Q494
open Finset

theorem V_jet_reflection (p : ℕ) (Q s10 : ZMod (p^2))
    (hu : ∀ i < p, 0 < i → IsUnit (i : ZMod (p^2)))
    (h36 : (36 : ZMod (p^2)) * (36 : ZMod (p^2))⁻¹ = 1)
    (hq : (36 : ZMod (p^2))^(p-1) = 1 + (p : ZMod (p^2)) * Q)
    (hd : ∀ n < p, (∑ l ∈ range (n+1), (n.choose l : ZMod (p^2))^4 *
      (1 + ((n : ZMod (p^2))-2*(l : ZMod (p^2)))*(harmonicCoeff (p^2) n -
        harmonicCoeff (p^2) (n-l) + 3*harmonicCoeff (p^2) l))) =
      (-1 : ZMod (p^2))^n * ((2*n).choose n : ZMod (p^2)))
    (hc : (p : ZMod (p^2)) * (∑ n ∈ range p,
      ((-1 : ZMod (p^2))^n * ((2*n).choose n : ZMod (p^2))) * ((36 : ZMod (p^2))⁻¹)^n) = (p : ZMod (p^2)) * s10) :
    (V p : ZMod (p^2)) = (1 + (p : ZMod (p^2)) * Q) *
      (-(4 * franelJet (p^2) p 1 franelCoeff + franelJet (p^2) p 0 franelCoeff) +
        (p : ZMod (p^2)) * (4 * franelJet (p^2) p 1 logCoeff + franelJet (p^2) p 0 logCoeff) +
        4 * (p : ZMod (p^2)) * franelJet (p^2) p 0 franelCoeff) + 4 * (p : ZMod (p^2)) * s10 := by
  have hp : (p : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hpow (n : ℕ) (hn : n < p) :
      (36 : ZMod (p^2))^(p-1-n) = (1+(p : ZMod (p^2)) * Q) * ((36 : ZMod (p^2))⁻¹)^n := by
    rw [← hq]
    calc
      _ = (36 : ZMod (p^2))^(p-1-n) * ((36 : ZMod (p^2)) *
          (36 : ZMod (p^2))⁻¹)^n := by rw [h36, one_pow, mul_one]
      _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : n ≤ p-1)]
  rw [V_reflection]
  push_cast
  refine Eq.trans ?_ ((congrArg (fun z : ZMod (p^2) => (1+(p : ZMod (p^2)) * Q)*z) (reflect_outer p)).trans ?_)
  · dsimp only
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_range.mp hn
    have hd' := hd n hn'
    rw [dougall_symmetrize n (harmonicCoeff (p^2))] at hd'
    rw [← reflect_row p n hn' hu hp hd', sum_mul, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [hpow n hn']
    ring
  · dsimp only
    linear_combination 4 * (1 + (p : ZMod (p^2))*Q) * hc + 4*Q*s10*hp

end Q494



