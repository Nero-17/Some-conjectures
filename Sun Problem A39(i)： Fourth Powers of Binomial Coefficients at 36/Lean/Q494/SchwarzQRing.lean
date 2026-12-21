import Mathlib

namespace Q494

set_option maxHeartbeats 1000000 in
theorem schwarz_q_ring (q x x1 x2 x3 H I J K c : ℂ)
    (hq : q ≠ 0) (hc : c ≠ 0) (hI : I ≠ 0)
    (h : q*x = H) (h1 : q*x1 = c*I) (h2 : q*x2 = c^2*J)
    (h3 : q*x3 = c^3*K) :
    q^4*(x^2*(x-16)^2*(x+4)^2*(3/2*x2^2-x3*x1)/x1^4) =
      H^2*(H-16*q)^2*(H+4*q)^2*(3/2*J^2-K*I)/I^4 := by
  rw [show x = H/q from (eq_div_iff hq).2 ((mul_comm x q).trans h),
    show x1 = c*I/q from (eq_div_iff hq).2 ((mul_comm x1 q).trans h1),
    show x2 = c^2*J/q from (eq_div_iff hq).2 ((mul_comm x2 q).trans h2),
    show x3 = c^3*K/q from (eq_div_iff hq).2 ((mul_comm x3 q).trans h3)]
  field_simp
  <;> ring

end Q494
