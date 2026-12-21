import Mathlib

namespace Q494
namespace Column

def diff (f : ℕ → ℤ) (k : ℕ) := f (k+1) - f k

def deg : ℕ → (ℕ → ℤ) → Prop
  | 0, f => ∀ k, diff f k = 0
  | n+1, f => deg n (diff f)

lemma add {n : ℕ} {f g : ℕ → ℤ} (hf : deg n f) (hg : deg n g) :
    deg n (fun k => f k + g k) := by
  induction n generalizing f g with
  | zero =>
    intro k
    have h := hf k
    have i := hg k
    change f (k+1) + g (k+1) - (f k + g k) = 0
    unfold diff at h i
    rw [sub_eq_zero.mp h, sub_eq_zero.mp i, sub_self]
  | succ n ih =>
    rw [deg, show diff (fun k => f k + g k) = fun k => diff f k + diff g k by
      funext k; unfold diff; ring]
    exact ih hf hg

lemma shift {n : ℕ} {f : ℕ → ℤ} (hf : deg n f) :
    deg n (fun k => f (k+1)) := by
  induction n generalizing f with
  | zero => exact fun k => hf (k+1)
  | succ n ih => exact ih (f := diff f) hf

lemma constMul {n : ℕ} {f : ℕ → ℤ} (hf : deg n f) (a : ℤ) :
    deg n (fun k => a * f k) := by
  induction n generalizing f with
  | zero =>
    intro k
    change a * f (k+1) - a * f k = 0
    rw [← mul_sub, show f (k+1) - f k = 0 from hf k, mul_zero]
  | succ n ih =>
    rw [deg, show diff (fun k => a * f k) = fun k => a * diff f k by
      funext k; unfold diff; ring]
    exact ih hf

lemma flat {f : ℕ → ℤ} (hf : deg 0 f) (k : ℕ) : f k = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (sub_eq_zero.mp (hf k)).trans ih

lemma mul {n m : ℕ} {f g : ℕ → ℤ} (hf : deg n f) (hg : deg m g) :
    deg (n+m) (fun k => f k * g k) := by
  induction n generalizing m f g with
  | zero =>
    rw [Nat.zero_add, show (fun k => f k * g k) = fun k => f 0 * g k by
      funext k; rw [flat hf k]]
    exact constMul hg _
  | succ n ih =>
    induction m generalizing g with
    | zero =>
      rw [Nat.add_zero, show (fun k => f k * g k) = fun k => g 0 * f k by
        funext k; rw [flat hg k, mul_comm]]
      exact constMul hf _
    | succ m inner =>
      rw [Nat.add_succ, deg, show diff (fun k => f k * g k) =
          fun k => diff f k * g (k+1) + f k * diff g k by
            funext k; unfold diff; ring]
      apply add
      · rw [Nat.succ_add, ← Nat.add_succ]
        exact ih (f := diff f) hf (shift hg)
      · exact inner (g := diff g) hg

lemma binom (j : ℕ) : deg j (fun k => (k.choose j : ℤ)) := by
  induction j with
  | zero => intro k; simp [diff]
  | succ j ih =>
    rw [deg, show diff (fun k => (k.choose (j+1) : ℤ)) =
        fun k => (k.choose j : ℤ) by
          funext k; simp [diff, Nat.choose_succ_succ]]
    exact ih

lemma expand {n : ℕ} {f : ℕ → ℤ} (hf : deg n f) :
    ∃ a : ℕ → ℤ, ∀ k : ℕ, f k = ∑ d ∈ Finset.range (n+1), a d * (k.choose d : ℤ) := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => f 0, fun k => ?_⟩
    simpa using flat hf k
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (f := diff f) hf
    refine ⟨fun d => Nat.casesOn (motive := fun _ => ℤ) d (f 0) a, ?_⟩
    intro k
    rw [Finset.sum_range_succ']
    change f k = (∑ d ∈ Finset.range (n+1), a d * (k.choose (d+1) : ℤ)) +
      f 0 * (k.choose 0 : ℤ)
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    induction k with
    | zero => simp
    | succ k hk =>
      have h := ha k
      unfold diff at h
      simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      rw [← h, add_assoc, ← hk, sub_add_cancel]

end Column

theorem t3_columns (j : ℕ) :
    ∃ a : ℕ → ℤ, ∀ k : ℕ, (8*(k:ℤ)+7)*(k.choose j : ℤ)^4 =
      ∑ d ∈ Finset.range (4*j+2), a d * (k.choose d : ℤ) := by
  have h : Column.deg 1 (fun k => 8*(k:ℤ)+7) := by
    intro k
    unfold Column.diff
    push_cast
    ring
  have h2 := Column.mul (Column.binom j) (Column.binom j)
  have h4 := Column.mul h (Column.mul h2 h2)
  rw [show 1 + (j+j+(j+j)) = 4*j+1 by omega] at h4
  obtain ⟨a, ha⟩ := Column.expand h4
  refine ⟨a, fun k => ?_⟩
  rw [← ha k]
  ring

end Q494

