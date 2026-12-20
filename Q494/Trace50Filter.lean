import Q494.CuspRoots

namespace Q494
open Finset

theorem trace50_filter {p : ℕ} {z : ℂ} (hp : 1 < p)
    (hz : IsPrimitiveRoot z p) (x pole : ℂ) (a b : ℕ → ℂ)
    (hb : ∀ j ∈ range p, HasSum (fun n => a n * (z ^ j * x) ^ n) (b j)) :
    HasSum (fun n => (p : ℂ) * a (p * n) * (x ^ p) ^ n)
      (∑ j ∈ range p, ((z ^ j)⁻¹ * pole + b j)) := by
  rw [sum_add_distrib, ← sum_mul, cusp_root_pole hp hz, zero_mul, zero_add]
  have hs (s : Finset ℕ) (h : s ⊆ range p) :
      HasSum (fun n => ∑ j ∈ s, a n * (z ^ j * x) ^ n) (∑ j ∈ s, b j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp only [sum_insert hj]
      exact (hb j (h (mem_insert_self j s))).add
        (ih (fun k hk => h (mem_insert_of_mem hk)))
  let f := fun n : ℕ => (if p ∣ n then (p : ℂ) * a n else 0) * x ^ n
  have hf : HasSum f (∑ j ∈ range p, b j) := by
    have he (n : ℕ) : (∑ j ∈ range p, a n * (z ^ j * x) ^ n) = f n := by
      simp only [mul_pow, ← mul_assoc, ← sum_mul, cusp_root_coeff hz, f]
    simpa only [he] using hs (range p) (fun _ h => h)
  have hi : Function.Injective (fun n : ℕ => p * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h
  have ho : ∀ n ∉ Set.range (fun k : ℕ => p * k), f n = 0 := by
    intro n hn
    have hd : ¬ p ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
    simp [f, hd]
  have he : f ∘ (fun n : ℕ => p * n) =
      (fun n : ℕ => (p : ℂ) * a (p * n) * (x ^ p) ^ n) := by
    funext n
    simp only [Function.comp_apply, f, if_pos (dvd_mul_right p n), pow_mul]
  rw [← he]
  exact (hi.hasSum_iff ho).2 hf

end Q494
