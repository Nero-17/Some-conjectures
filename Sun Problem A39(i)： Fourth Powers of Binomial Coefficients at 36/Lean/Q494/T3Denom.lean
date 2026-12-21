import Q494.Defs
import Q494.T3Columns

namespace Q494
open Finset

theorem t3_zero_column (n : ℕ) :
    (∑ k ∈ range n, (8 * (k : ℤ) + 7)) = (n : ℤ) * (4 * n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem t3_hockey (n d : ℕ) :
    (∑ k ∈ range n, (k.choose d : ℤ)) = (n.choose (d+1) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, add_comm]

theorem t3_cross (n d : ℕ) :
    (d+1) * n.choose (d+1) = n * (n-1).choose d := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one]
    induction n generalizing d with
    | zero =>
      cases d with
      | zero => decide
      | succ d => simp [Nat.choose_eq_zero_of_lt (show 1 < d+1+1 by omega)]
    | succ n ih =>
      rw [Nat.choose_succ_succ (n+1) d]
      cases d with
      | zero =>
        simp [Nat.choose_one_right, Nat.add_comm]
      | succ d =>
        have h := ih (d+1)
        have g := ih d
        rw [Nat.choose_succ_succ n d]
        rw [Nat.choose_succ_succ n d] at g
        nlinarith

private theorem t3_strip (p a t : ℕ) (hp : p.Prime) (m x : ℕ)
    (hm : 0 < m) (hb : m < p^(t+1)) (hx : p^a ∣ m*x) :
    p^a ∣ p^t*x := by
  by_cases h : p ∣ m
  · obtain ⟨r, rfl⟩ := h
    cases t with
    | zero =>
      rw [pow_one] at hb
      exact False.elim ((not_lt_of_ge (Nat.le_of_dvd hm (dvd_mul_right p r))) hb)
    | succ t =>
      rw [pow_succ' p (t+1)] at hb
      have hr := Nat.lt_of_mul_lt_mul_left hb
      have he := t3_strip p a t hp r (p*x) (by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hm)
        hr (by convert hx using 1; ring)
      rw [pow_succ, mul_assoc]
      exact he
  · have hc := (hp.coprime_iff_not_dvd.mpr h).pow_left a
    exact dvd_mul_of_dvd_right (hc.dvd_of_dvd_mul_left hx) _
termination_by t

private theorem t3_bound (j : ℕ) (hj : 0 < j) :
    4*j+2 < 2^(2*j+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j =>
      have h := ih (by omega)
      rw [show 2*(j.succ.succ)+1 = 2*j.succ+1+2 by omega, pow_add]
      simp only [Nat.succ_eq_add_one] at h ⊢
      omega

theorem t3_local_term (n p a j d : ℕ) (hp : p = 2 ∨ p = 3)
    (ha : p^a ∣ n) (hj : 0 < j) (hd : d < 4*j+2) :
    p^a ∣ 36^j * n.choose (d+1) := by
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hb : d+1 < p^(2*j+1) :=
    lt_of_le_of_lt hd ((t3_bound j hj).trans_le
      (Nat.pow_le_pow_left hprime.two_le _))
  have he := t3_strip p a (2*j) hprime (d+1) (n.choose (d+1)) (by omega)
    hb (by rw [t3_cross]; exact dvd_mul_of_dvd_left ha _)
  apply he.trans
  apply Nat.mul_dvd_mul_right
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (by rcases hp with rfl | rfl <;> decide) _

theorem t3_local (n p a : ℕ) (hp : p = 2 ∨ p = 3) (ha : p^a ∣ n) :
    (p : ℤ)^a ∣ V n := by
  have hrect : V n = ∑ j ∈ range n, (∑ k ∈ range n,
      (8 * (k : ℤ) + 7) * (k.choose j : ℤ)^4) * 36^j := by
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    unfold V S
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum]
    refine sum_subset (range_mono (mem_range.mp hk)) fun j _ hj => ?_
    simp only [mem_range] at hj
    simp [Nat.choose_eq_zero_of_lt (show k < j by omega)]
  rw [hrect]
  refine Finset.dvd_sum fun j _ => ?_
  by_cases hj : j = 0
  · subst j
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, pow_zero,
      t3_zero_column]
    exact dvd_mul_of_dvd_left (by exact_mod_cast ha) _
  obtain ⟨c, hc⟩ := t3_columns j
  simp only [hc]
  rw [sum_comm, sum_mul]
  refine Finset.dvd_sum fun d hd => ?_
  rw [← mul_sum, t3_hockey, mul_assoc, mul_comm (n.choose (d+1) : ℤ)]
  apply dvd_mul_of_dvd_right
  exact_mod_cast t3_local_term n p a j d hp ha (by omega) (mem_range.mp hd)

end Q494
