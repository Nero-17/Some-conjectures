import Q494.DigitBlock
import Q494.DigitFactor

namespace Q494

private theorem digit_rem_cast (p m n : ℕ) [Fact p.Prime] (hp : 2 < p) (hn : n < p) :
    (digitRem p m n : ZMod (p^2)) =
    ((p-1).factorial : ZMod (p^2))^m *
      ((n.factorial : ZMod (p^2)) * (1+(p : ZMod (p^2))*(m : ZMod (p^2))*harmonicCoeff (p^2) n)) := by
  unfold digitRem
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  have hfull := fun k => digit_full p k hp
  have hpart := digit_partial p m n hn
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hfull hpart
  simp only [hfull, hpart, Finset.prod_const, Finset.card_range]

private theorem digit_fact_unit (p n : ℕ) [Fact p.Prime] (hn : n < p) :
    IsUnit (n.factorial : ZMod (p^2)) := by
  have hc : n.factorial.Coprime p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (fun h => (not_le.mpr hn) (((Fact.out : p.Prime).dvd_factorial).mp h))).symm
  exact (ZMod.unitOfCoprime _ (hc.pow_right 2)).isUnit

private theorem digit_cancel {R : Type*} [CommRing R] (p X Y a b c : R)
    (hz : p^2 = 0) (h : X * (1+p*b) * (1+p*c) = Y * (1+p*a)) :
    X = Y * (1+p*(a-b-c)) := by
  have h' : X * (1+p*(b+c)) = Y * (1+p*a) := by
    linear_combination h - X*b*c*hz
  linear_combination (1-p*(b+c))*h' + (X*(b+c)^2 - Y*a*(b+c))*hz

set_option maxHeartbeats 1600000 in
theorem digit_choose (p m n j r : ℕ) [Fact p.Prime] (hp : 2 < p) (hn : n < p)
    (hj : j ≤ m) (hr : r ≤ n) :
    ((m*p+n).choose (j*p+r) : ZMod (p^2)) =
    (m.choose j : ZMod (p^2)) * (n.choose r : ZMod (p^2)) *
      (1+(p : ZMod (p^2))*((m : ZMod (p^2))*harmonicCoeff (p^2) n - (j : ZMod (p^2))*harmonicCoeff (p^2) r -
        ((m-j : ℕ) : ZMod (p^2))*harmonicCoeff (p^2) (n-r))) := by
  apply digit_cancel
  · rw [← Nat.cast_pow, ZMod.natCast_self]
  have h := congrArg (fun x : ℕ => (x : ZMod (p^2))) (digit_factor p m n j r hp hj hr)
  dsimp only at h
  simp only [Nat.cast_mul] at h
  rw [digit_rem_cast p j r hp (by omega), digit_rem_cast p (m-j) (n-r) hp (by omega),
    digit_rem_cast p m n hp hn] at h
  have hc := congrArg (fun x : ℕ => (x : ZMod (p^2))) (Nat.choose_mul_factorial_mul_factorial hr)
  dsimp only at hc
  simp only [Nat.cast_mul] at hc
  rw [← hc, show ((p-1).factorial : ZMod (p^2))^m =
    ((p-1).factorial : ZMod (p^2))^j * ((p-1).factorial : ZMod (p^2))^(m-j) by
      rw [← pow_add, Nat.add_sub_of_le hj]] at h
  have hu := digit_fact_unit p (p-1) (by omega)
  apply ((((hu.pow j).mul (hu.pow (m-j))).mul (digit_fact_unit p r (by omega))).mul
    (digit_fact_unit p (n-r) (by omega))).mul_left_cancel
  linear_combination h

end Q494

