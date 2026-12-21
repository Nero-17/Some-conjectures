import Mathlib

namespace Q494

section Euler
variable {R : Type*} [CommRing R]

def franelL (θ : R →+ R) (t A : R) : R :=
  θ (θ (θ A)) -
    2*t*(6*θ (θ (θ A)) + 9*θ (θ A) + 5*θ A + A) -
    4*t^2*(16*θ (θ (θ A)) + 48*θ (θ A) + 47*θ A + 15*A)

def franelD (t : R) : R := 1 - 12*t - 64*t^2

def franelE (θ : R →+ R) (t A : R) : R :=
  2*franelD t*A*θ (θ A) - franelD t*(θ A)^2 +
    θ (franelD t)*A*θ A - 4*(t+15*t^2)*A^2

theorem franelE_derivative (θ : R →+ R)
    (mul : ∀ x y, θ (x*y) = θ x*y + x*θ y)
    (t A : R) (ht : θ t = t) :
    θ (franelE θ t A) = 2*A*franelL θ t A := by
  have h1 : θ 1 = 0 := by
    have h := mul 1 1
    simp only [one_mul, mul_one] at h
    exact (add_left_cancel (show θ 1 + θ 1 = θ 1 + 0 by rw [← h, add_zero]))
  have hn (n : ℕ) : θ (n : R) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, map_add, ih, h1, add_zero]
  have h2 : θ 2 = 0 := by simpa using hn 2
  have h4 : θ 4 = 0 := by simpa using hn 4
  have h12 : θ 12 = 0 := by simpa using hn 12
  have h15 : θ 15 = 0 := by simpa using hn 15
  have h64 : θ 64 = 0 := by simpa using hn 64
  simp only [franelE, franelD, franelL, pow_two, map_add, map_sub, mul,
    ht, h1, h2, h4, h12, h15, h64, map_zero]
  ring

end Euler

theorem franelL_tail_dvd (p fp prev t : ℤ) (n : ℕ) (h : p ∣ prev) :
    p^2 ∣ -p^3*fp*t^n - 4*p*(16*p^2-1)*prev*t^(n+1) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-p*fp*t^n - 4*(16*p^2-1)*k*t^(n+1), by ring⟩

theorem franelE_exception_p (p c : ℤ) (hp : p ≠ 0)
    (h : p^3 ∣ p*c) : p^2 ∣ c := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, mul_left_cancel₀ hp (hk.trans (by ring))⟩

theorem franelE_exception_top (p prev factor : ℤ) (h : p ∣ prev) :
    p^2 ∣ factor * prev^2 :=
  dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _

theorem franelE_coeff_dvd (p : ℕ) (hp : p.Prime) (c : ℕ → ℤ)
    (hzero : c 0 = 0) (hdeg : ∀ n, 2*p < n → c n = 0)
    (hd : ∀ n : ℕ, (p : ℤ)^2 ∣ (n : ℤ)*c n)
    (hmid : (p : ℤ)^3 ∣ (p : ℤ)*c p)
    (prev factor : ℤ) (hprev : (p : ℤ) ∣ prev)
    (htop : c (2*p) = factor * prev^2) (n : ℕ) :
    (p : ℤ)^2 ∣ c n := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hlarge : 2*p < n
  · rw [hdeg n hlarge]
    exact dvd_zero _
  by_cases hm : p ∣ n
  · obtain ⟨k, rfl⟩ := hm
    have hk : k ≤ 2 := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      simpa only [mul_comm p 2] using le_of_not_gt hlarge
    interval_cases k
    · simp [hzero]
    · simpa using franelE_exception_p p (c p) hprime.ne_zero hmid
    · rw [mul_comm p 2, htop]
      exact franelE_exception_top _ _ _ hprev
  have hn : ¬ (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hm
  obtain ⟨a, ha⟩ := hd n
  have hc : (p : ℤ) ∣ c n := by
    have hmul : (p : ℤ) ∣ (n : ℤ)*c n := ⟨p*a, ha.trans (by ring)⟩
    exact (hprime.dvd_or_dvd hmul).resolve_left hn
  obtain ⟨b, hb⟩ := hc
  rw [hb] at ha ⊢
  have hb' : (p : ℤ) ∣ b := by
    have hmul : (p : ℤ) ∣ (n : ℤ)*b :=
      ⟨a, mul_left_cancel₀ hprime.ne_zero (by linear_combination ha)⟩
    exact (hprime.dvd_or_dvd hmul).resolve_left hn
  rw [pow_two]
  exact mul_dvd_mul_left _ hb'

end Q494
