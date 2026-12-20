import Q494.SchwarzPrincipal

namespace Q494
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

theorem schwarz_parts_of_poly (t S : K) (P : Polynomial K)
    (ht : t ≠ 0) (hd : franelD t ≠ 0)
    (hpoly : S*(t*franelD t)^2 = P.eval t) (hdeg : P.natDegree ≤ 4)
    (ha : P.coeff 0 = 1/2) (hb : P.coeff 1 = 4-12)
    (he : P.coeff 4 = (15/32)*64^2)
    (hp : P.eval (1/16) = (3/8)*((1/16)*(-12-128*(1/16)))^2)
    (hm : P.eval (-1/4) = (3/8)*((-1/4)*(-12-128*(-1/4)))^2) :
    SchwarzParts t S ((1-0^2)/2) ((1-(1/2)^2)/2) ((1-(1/2)^2)/2) 4
      ((1-(1/4)^2)/2) := by
  have hexp (z : K) : P.eval z = P.coeff 0 + P.coeff 1*z +
      P.coeff 2*z^2 + P.coeff 3*z^3 + P.coeff 4*z^4 := by
    have h : P = C (P.coeff 4) * X^4 + C (P.coeff 3) * X^3 +
        C (P.coeff 2) * X^2 + C (P.coeff 1) * X^1 + C (P.coeff 0) * X^0 := by
      ext n
      simp only [coeff_add, coeff_C_mul_X_pow]
      by_cases hn : n ≤ 4
      · interval_cases n <;> simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n)]
        split_ifs <;> first | omega | simp
    conv_lhs => rw [h]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [hexp] at hpoly hp hm
  exact schwarz_parts_of_principal t S (P.coeff 0) (P.coeff 1) (P.coeff 2)
    (P.coeff 3) (P.coeff 4) ht hd hpoly ha hb he hp hm

end Q494
