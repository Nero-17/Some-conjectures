import Q494.ReflectRow
import Q494.HarmonicPair

namespace Q494
open Finset

def psHarmonic (k : ℕ) : ℚ := ∑ i ∈ range k, ((i+1 : ℕ) : ℚ)⁻¹

def PauleSchneider : Prop := ∀ n : ℕ,
    (∑ l ∈ range (n+1), (n.choose l : ℚ)^4 *
      (1 + 4*((n : ℚ)-2*l)*(psHarmonic n-psHarmonic (n-l)))) =
      (-1 : ℚ)^n * (2*n).choose n

private def psNum (n k : ℕ) : ℤ :=
  ∑ i ∈ range k, ((n.factorial / (i+1) : ℕ) : ℤ)

private def psCleared (n : ℕ) : ℤ :=
  ∑ l ∈ range (n+1), (n.choose l : ℤ)^4 *
    ((n.factorial : ℤ) + 4*((n : ℤ)-2*l)*(psNum n n-psNum n (n-l)))

private theorem psNum_cast {R : Type*} [CommRing R] (n k : ℕ) (hk : k ≤ n)
    (v : ℕ → R) (hv : ∀ i < n, ((i+1 : ℕ) : R)*v i = 1) :
    (psNum n k : R) = (n.factorial : R) * ∑ i ∈ range k, v i := by
  unfold psNum
  rw [Int.cast_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Int.cast_natCast]
  have h := Nat.div_mul_cancel (Nat.dvd_factorial (Nat.succ_pos i)
    (show i+1 ≤ n from le_trans (mem_range.mp hi) hk))
  have he := congrArg (Nat.cast : ℕ → R) h
  rw [Nat.cast_mul] at he
  rw [← he, mul_assoc, hv i (lt_of_lt_of_le (mem_range.mp hi) hk), mul_one]

private theorem psCleared_cast {R : Type*} [CommRing R] (n : ℕ)
    (v : ℕ → R) (hv : ∀ i < n, ((i+1 : ℕ) : R)*v i = 1) :
    (psCleared n : R) = (n.factorial : R) *
      ∑ l ∈ range (n+1), (n.choose l : R)^4 *
        (1 + 4*((n : R)-2*l)*((∑ i ∈ range n, v i)-(∑ i ∈ range (n-l), v i))) := by
  unfold psCleared
  rw [Int.cast_sum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  push_cast
  rw [psNum_cast n n le_rfl v hv, psNum_cast n (n-l) (Nat.sub_le _ _) v hv]
  ring

private theorem ps_integer (hps : PauleSchneider) (n : ℕ) :
    psCleared n = (n.factorial : ℤ) * ((-1 : ℤ)^n * (2*n).choose n) := by
  apply Int.cast_injective (α := ℚ)
  rw [psCleared_cast n (fun i => ((i+1 : ℕ) : ℚ)⁻¹)
    (by intro i _; exact mul_inv_cancel₀ (by positivity))]
  have h := hps n
  unfold psHarmonic at h
  rw [h]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem reflect_dougall (hps : PauleSchneider) (p : ℕ)
    (hu : ∀ i < p, 0 < i → IsUnit (i : ZMod (p^2))) :
    ∀ n < p, (∑ l ∈ range (n+1), (n.choose l : ZMod (p^2))^4 *
      (1 + ((n : ZMod (p^2))-2*(l : ZMod (p^2)))*(harmonicCoeff (p^2) n -
        harmonicCoeff (p^2) (n-l) + 3*harmonicCoeff (p^2) l))) =
      (-1 : ZMod (p^2))^n * (2*n).choose n := by
  intro n hn
  rw [dougall_symmetrize n (harmonicCoeff (p^2))]
  have hf : IsUnit (n.factorial : ZMod (p^2)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact (hu _ hn (by omega)).mul (ih (by omega))
  have h := congrArg (Int.cast : ℤ → ZMod (p^2)) (ps_integer hps n)
  rw [psCleared_cast n (fun i => ((i+1 : ℕ) : ZMod (p^2))⁻¹)
    (by intro i hi; exact ZMod.mul_inv_of_unit _ (hu _ (by omega) (by omega)))] at h
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  obtain ⟨u, he⟩ := hf
  rw [← he] at h
  simpa only [← mul_assoc, Units.inv_mul, one_mul, harmonicCoeff] using
    congrArg (fun x : ZMod (p^2) => (↑(u⁻¹) : ZMod (p^2)) * x) h

end Q494
