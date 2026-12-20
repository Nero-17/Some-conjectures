import Q494.Puiseux67EtaGlobal

open Polynomial Q494.Eta
noncomputable section
namespace Q494.Puiseux67

variable (k : Type*) [Field k] [IsAlgClosed k]
set_option maxHeartbeats 1200000

theorem primitive_three (h3 : (3 : k) ≠ 0) : ∃ ζ : k, IsPrimitiveRoot ζ 3 := by
  let P : k[X] := X^2 + X + 1
  have hd : P.natDegree = 2 := by unfold P; compute_degree!
  have hne : P.degree ≠ 0 := by
    intro e
    unfold Polynomial.natDegree at hd
    rw [e] at hd
    contradiction
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P (by first | exact hne | omega)
  have he : z^2 + z + 1 = 0 := by simpa [P, IsRoot] using hz
  have h1 : z ≠ 1 := by
    intro h
    rw [h] at he
    apply h3
    linear_combination he
  have hpow : z^3 = 1 := by linear_combination (z-1)*he
  have h2 : z^2 ≠ 1 := by
    intro hh
    apply h1
    linear_combination hpow - z*hh
  refine ⟨z, hpow, ?_⟩
  intro n hn
  have hr : z^(n%3) = 1 := by
    calc
      _ = z^(n%3 + 3*(n/3)) := by rw [pow_add, pow_mul, hpow, one_pow, mul_one]
      _ = 1 := by rw [Nat.mod_add_div]; exact hn
  apply Nat.dvd_of_mod_eq_zero
  have hm : n%3 < 3 := Nat.mod_lt n (by decide)
  by_contra hh
  rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with e | e
  · rw [e, pow_one] at hr
    exact h1 hr
  · rw [e] at hr
    exact h2 hr

theorem eta_global_prime (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 7 < p)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (A B : (FractionRing k[X])[X]) (da : 0 < A.natDegree) (db : 0 < B.natDegree)
    (hf : Newton.phi (C (algebraMap k[X] (FractionRing k[X]) X)) X = A * B) : False := by
  have h3 : (3 : k) ≠ 0 := by
    intro hz
    have hd := (CharP.cast_eq_zero_iff k p 3).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have h2 : (2 : k) ≠ 0 := by
    intro hz
    have hd := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h24 : (24 : k) ≠ 0 := by
    rw [show (24 : k) = 2^3 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 3 h2) h3
  obtain ⟨ζ, hζ⟩ := primitive_three k h3
  exact eta_global k h24 h hζ A B da db hf

end Q494.Puiseux67
