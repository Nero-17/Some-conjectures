import Q494.DoubleMap

namespace Q494
open Polynomial

theorem jet50_theta_eq_const_of_multiples {p : ℕ} [Fact p.Prime]
    (F : (ZMod p)[X]) (h : doubleTheta p F = 0)
    (hm : ∀ n : ℕ, 0 < n → p ∣ n → F.coeff n = 0) :
    F = C (F.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [show (C (F.coeff 0)).coeff n.succ = 0 by simp]
    by_cases hd : p ∣ n.succ
    · exact hm _ (Nat.succ_pos _) hd
    have hn : (↑n.succ : ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff _ _).mp hd
    have hc := congrArg (fun P : (ZMod p)[X] => P.coeff n.succ) h
    change (X * derivative F).coeff n.succ = (0 : (ZMod p)[X]).coeff n.succ at hc
    rw [coeff_X_mul, coeff_derivative, coeff_zero] at hc
    simpa [Nat.cast_succ, mul_eq_zero, show (n : ZMod p) + 1 ≠ 0 by
      simpa using hn] using hc

theorem jet50_theta_eq_const {p : ℕ} [Fact p.Prime]
    (F : (ZMod p)[X]) (hd : F.natDegree < p) (h : doubleTheta p F = 0) :
    F = C (F.coeff 0) := by
  apply jet50_theta_eq_const_of_multiples F h
  intro n hn hpn
  exact coeff_eq_zero_of_natDegree_lt (hd.trans_le (Nat.le_of_dvd hn hpn))

theorem jet50_theta_eq_const₂ {p : ℕ} [Fact p.Prime]
    (F : (ZMod p)[X]) (hd : F.natDegree < 2*p) (h : doubleTheta p F = 0)
    (hp : F.coeff p = 0) : F = C (F.coeff 0) := by
  apply jet50_theta_eq_const_of_multiples F h
  intro n hn hpn
  obtain ⟨k, rfl⟩ := hpn
  by_cases hk : k = 1
  · simpa [hk] using hp
  have hk2 : 2 ≤ k := by
    have hk0 : k ≠ 0 := by intro e; simp [e] at hn
    omega
  exact coeff_eq_zero_of_natDegree_lt (hd.trans_le (by
    rw [Nat.mul_comm 2 p]
    exact Nat.mul_le_mul_left p hk2))

end Q494
