import Q494.EtaXBridge

namespace Q494.Eta.XCert

variable {R : Type*} [CommRing R] (q : R)

theorem isUnit_eulerValue (hq : q^13 = 0) (m : ℕ) (hm : 0 < m) :
    IsUnit (eulerValue q m) := by
  unfold eulerValue
  have prod_unit (n : ℕ) (f : ℕ → R) (h : ∀ i, IsUnit (f i)) :
      IsUnit (∏ i ∈ Finset.range n, f i) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ]; exact ih.mul (h n)
  apply prod_unit
  intro i
  have hn : (q ^ (m*(i+1)))^13 = 0 := by
    rw [← pow_mul, Nat.mul_comm _ 13, pow_mul, hq, zero_pow (by positivity)]
  let v := q ^ (m*(i+1))
  have hv : (1-v)*(∑ j ∈ Finset.range 13, v^j) = 1 := by
    have he := geom_sum_mul v 13
    change v^13 = 0 at hn
    rw [hn] at he
    linear_combination -he
  exact ⟨⟨_, _, hv, (mul_comm _ _).trans hv⟩, rfl⟩

theorem qX_from_eta (hq : q^13 = 0) (x : R)
    (a b : R)
    (ha : a = (eulerValue q 1 * eulerValue q 2)^2)
    (hb : b = (eulerValue q 5 * eulerValue q 10)^2)
    (hx : x * (a*b) = a^2 + 6*q*(a*b) + 25*q^2*b^2) :
    x = evalInt q qX := by
  apply eta_X_unique q hq x a b ha hb _ hx
  rw [ha, hb]
  exact (((isUnit_eulerValue q hq 1 (by decide)).mul
    (isUnit_eulerValue q hq 2 (by decide))).pow 2).mul
    (((isUnit_eulerValue q hq 5 (by decide)).mul
      (isUnit_eulerValue q hq 10 (by decide))).pow 2)

end Q494.Eta.XCert
