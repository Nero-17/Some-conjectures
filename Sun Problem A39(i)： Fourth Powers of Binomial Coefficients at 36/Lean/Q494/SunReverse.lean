import Mathlib

namespace Q494.Modular
open Polynomial

theorem sun_reverse_eval {n : ℕ} {P : Polynomial ℂ} (hd : P.natDegree ≤ n)
    {x : ℂ} (hx : x ≠ 0) :
    (1 / x)^n * P.eval x = ∑ i ∈ Finset.range (n+1), P.coeff (n-i) * (1 / x)^i := by
  have he : P.eval x = ∑ i ∈ Finset.range (n+1), P.coeff i * x^i := by
    have h := congrArg (evalRingHom x) P.as_sum_range_C_mul_X_pow
    simp only [map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X] at h
    refine h.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd)) ?_)
    intro i hi hn
    rw [Finset.mem_range] at hn
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i), zero_mul]
  rw [he, Finset.mul_sum]
  have hrev := Finset.sum_range_reflect (fun i => P.coeff (n-i) * (1 / x)^i) (n+1)
  rw [← hrev]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [Nat.add_sub_cancel, show n-(n-i) = i by omega, one_div, inv_pow, inv_pow]
  apply mul_left_cancel₀ (pow_ne_zero n hx)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx),one_mul]
  conv_rhs => lhs; rw [show n = i + (n-i) by omega, pow_add]
  field_simp

theorem sun_reverse_trace {p : ℕ} (hp : 0 < p) {P : Polynomial ℂ}
    (hd : P.natDegree ≤ p) (h0 : P.eval 0 = 0) {x s : ℂ}
    (hx : x ≠ 0) (he : x * s = P.eval x) :
    (1/x)^(p-1)*s = ∑ i ∈ Finset.range p, P.coeff (p-i) * (1/x)^i := by
  have hc : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact h0
  have h := sun_reverse_eval hd hx
  rw [Finset.sum_range_succ,Nat.sub_self,hc,zero_mul,add_zero,← he] at h
  rw [← h, show (1/x)^p = (1/x)^(p-1) * (1/x) by
    rw [← pow_succ, Nat.sub_add_cancel hp]]
  field_simp

theorem sun_reverse_coeff {p : ℕ} (hp : 0 < p) {P : Polynomial ℂ}
    (hd : P.natDegree ≤ 2*p) {x s : ℂ}
    (hx : x ≠ 0) (he : x^(p+1) * s = P.eval x) :
    (1/x)^(p-1)*s = ∑ i ∈ Finset.range (2*p+1), P.coeff (2*p-i) * (1/x)^i := by
  rw [← sun_reverse_eval hd hx, ← he,show (1/x)^(2*p) = (1/x)^(p-1)*(1/x)^(p+1) by
    rw [← pow_add,show p-1+(p+1) = 2*p by omega]]
  rw [mul_assoc, ← mul_assoc ((1/x)^(p+1)), ← mul_pow, one_div, inv_mul_cancel₀ hx,
      one_pow, one_mul]

end Q494.Modular

