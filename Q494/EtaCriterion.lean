import Mathlib

namespace Q494.Eta

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def hRow : Row := ⟨3,-1,1,-3⟩
def uRow : Row := ⟨2,2,-2,-2⟩

def Newman (r : Row) : Prop :=
  r.a + r.b + r.c + r.d = 0 ∧
  (24 : ℤ) ∣ r.a + 2*r.b + 5*r.c + 10*r.d ∧
  (24 : ℤ) ∣ 10*r.a + 5*r.b + 2*r.c + r.d ∧
  ∃ x : ℚ, (2 : ℚ)^r.b * 5^r.c * 10^r.d = x^2

theorem h_newman : Newman hRow := by
  refine ⟨by decide, by decide, by decide, 1/20, ?_⟩
  norm_num [hRow]

theorem u_newman : Newman uRow := by
  refine ⟨by decide, by decide, by decide, 1/25, ?_⟩
  norm_num [uRow]

def contribution (d m : ℕ) (r : ℤ) : ℚ :=
  10 * r * (Nat.gcd d m : ℚ)^2 / (24 * Nat.gcd d (10/d) * d * m)

def orderAt (r : Row) (d : ℕ) : ℚ :=
  contribution d 1 r.a + contribution d 2 r.b +
  contribution d 5 r.c + contribution d 10 r.d

noncomputable def quotient (η : ℂ → ℂ) (r : Row) (z : ℂ) : ℂ :=
  η z ^ r.a * η (2*z) ^ r.b * η (5*z) ^ r.c * η (10*z) ^ r.d

def invariant10 (f : ℂ → ℂ) : Prop :=
  ∀ (a b c d : ℤ), a*d-b*c = 1 → 10 ∣ c → ∀ z : ℂ, 0 < z.im →
    f ((a*z+b)/(c*z+d)) = f z

/-- Rouse–Webb, p. 2, (2) and Ligozat, level 10 and weight zero.
The order functional uses the local parameter of the compactified curve. -/
structure RouseWebb (η : ℂ → ℂ) (ord : (ℂ → ℂ) → ℕ → ℕ → ℚ) : Prop where
  newman : ∀ r, Newman r → invariant10 (quotient η r)
  ligozat : ∀ r, Newman r → ∀ c d : ℕ, 0 < c → 0 < d → d ∣ 10 →
    Nat.Coprime c d → ord (quotient η r) c d = orderAt r d

theorem orders_calculated :
    (orderAt hRow 10, orderAt hRow 1, orderAt hRow 2, orderAt hRow 5) =
      (-1,1,0,0) ∧
    (orderAt uRow 10, orderAt uRow 1, orderAt uRow 2, orderAt uRow 5) =
      (-1,1,1,-1) := by
  norm_num [orderAt, contribution, hRow, uRow, Nat.gcd]

theorem modular_units {η : ℂ → ℂ} {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (rw10 : RouseWebb η ord) :
    invariant10 (quotient η hRow) ∧ invariant10 (quotient η uRow) ∧
    (ord (quotient η hRow) 1 10, ord (quotient η hRow) 1 1,
      ord (quotient η hRow) 1 2, ord (quotient η hRow) 1 5) = (-1,1,0,0) ∧
    (ord (quotient η uRow) 1 10, ord (quotient η uRow) 1 1,
      ord (quotient η uRow) 1 2, ord (quotient η uRow) 1 5) = (-1,1,1,-1) := by
  refine ⟨rw10.newman _ h_newman, rw10.newman _ u_newman, ?_⟩
  have aux (r : Row) (hr : Newman r) (d : ℕ) (hd : 0 < d) (hv : d ∣ 10) :
      ord (quotient η r) 1 d = orderAt r d :=
    rw10.ligozat r hr 1 d (by decide) hd hv (by simp)
  rw [aux _ h_newman 10 (by decide) (by decide), aux _ h_newman 1 (by decide) (by decide),
      aux _ h_newman 2 (by decide) (by decide), aux _ h_newman 5 (by decide) (by decide),
      aux _ u_newman 10 (by decide) (by decide), aux _ u_newman 1 (by decide) (by decide),
      aux _ u_newman 2 (by decide) (by decide), aux _ u_newman 5 (by decide) (by decide)]
  exact orders_calculated

theorem quotient_ne_zero {η : ℂ → ℂ} (hη : ∀ z : ℂ, 0 < z.im → η z ≠ 0)
    (r : Row) (z : ℂ) (hz : 0 < z.im) : quotient η r z ≠ 0 := by
  have h2 := hη (2*z) (by simp [Complex.mul_im]; positivity)
  have h5 := hη (5*z) (by simp [Complex.mul_im]; positivity)
  have h10 := hη (10*z) (by simp [Complex.mul_im]; positivity)
  unfold quotient
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hη z hz))
    (zpow_ne_zero _ h2)) (zpow_ne_zero _ h5)) (zpow_ne_zero _ h10)

end Q494.Eta
