import Q494.T3Telescope
import Q494.T3Step

namespace Q494
open A202750 AddMonoidAlgebra

theorem t3_ct_sum (A B C : L ℚ) (n : ℕ)
    (h : let Q := (toL (lL 36) : L ℚ)
         ∀ k : ℕ, k ≤ n → ct (Q ^ k * (-Q - 7)) =
          ct (Q ^ k * ((Q - 1) * th px A - th px (Q - 1) * A)) +
          ct (Q ^ k * ((Q - 1) * th py B - th py (Q - 1) * B)) +
          ct (Q ^ k * ((Q - 1) * th pz C - th pz (Q - 1) * C))) :
    (Q494.V (n+1) : ℚ) / ((n : ℚ)+1) =
      ct ((toL (lL 36) : L ℚ) ^ n * (7 - (th px A + th py B + th pz C))) := by
  apply (div_eq_iff (by positivity : (n : ℚ) + 1 ≠ 0)).mpr
  rw [mul_comm]
  refine t3_telescope (fun k => ct ((toL (lL 36) : L ℚ) ^ k *
    (7 - (th px A + th py B + th pz C)))) n ?_ ?_
  · simpa using t3_ct_initial A B C
  · intro k hk
    have step := t3step (toL (lL 36)) A B C k (h k hk.le)
    rw [t3_ct_pow] at step
    exact step

end Q494
