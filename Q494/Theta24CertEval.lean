import Q494.Theta24Cert

namespace Q494.Eta.Theta24Cert

open Finset

variable {R : Type*} [CommRing R]

def eval (q : R) (a : List ℤ) : R :=
  ∑ i ∈ range 19, (a.getD i 0 : R) * q ^ i

theorem getD_map19 (f : ℕ → ℤ) {i : ℕ} (hi : i < 19) :
    ((List.range 19).map f).getD i 0 = f i := by
  simp [List.getD, List.getElem?_eq_getElem, hi]

theorem eval_add (q : R) (a b : List ℤ) :
    eval q (add a b) = eval q a + eval q b := by
  unfold eval add
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [getD_map19 _ (mem_range.mp hi), Int.cast_add, add_mul]

theorem eval_sub (q : R) (a b : List ℤ) :
    eval q (sub a b) = eval q a - eval q b := by
  unfold eval sub
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [getD_map19 _ (mem_range.mp hi), Int.cast_sub, sub_mul]

theorem eval_scale (q : R) (k : ℤ) (a : List ℤ) :
    eval q (scale k a) = (k : R) * eval q a := by
  unfold eval scale
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [getD_map19 _ (mem_range.mp hi), Int.cast_mul, mul_assoc]

theorem eval_shift {q : R} (hq : q ^ 19 = 0) (a : List ℤ) :
    eval q (shift a) = q * eval q a := by
  unfold eval shift
  rw [show 19 = 18 + 1 from rfl, sum_range_succ', sum_range_succ
    (fun i => (a.getD i 0 : R) * q ^ i) 18, mul_add, mul_sum]
  have hz : q * ((a.getD 18 0 : R) * q ^ 18) = 0 := by
    rw [mul_left_comm, ← pow_succ', hq, mul_zero]
  rw [hz]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp [List.getD, pow_succ', mul_left_comm]
  · simp [List.getD]

private theorem list_sum_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem eval_conv {q : R} (hq : q ^ 19 = 0) (a b : List ℤ) :
    eval q (conv a b) = eval q a * eval q b := by
  let F (p : ℕ × ℕ) := (a.getD p.1 0 : R) * q ^ p.1 *
    ((b.getD p.2 0 : R) * q ^ p.2)
  calc
    _ = ∑ n ∈ range 19, ∑ i ∈ range (n+1), F (i, n-i) := by
      unfold eval conv
      refine sum_congr rfl fun n hn => ?_
      rw [getD_map19 _ (mem_range.mp hn), list_sum_range, Int.cast_sum, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have h := Nat.le_of_lt_succ (mem_range.mp hi)
      dsimp [F]
      rw [Int.cast_mul, show q ^ n = q ^ i * q ^ (n-i) by
        rw [← pow_add, Nat.add_sub_of_le h]]
      ring
    _ = ∑ p ∈ ((range 19) ×ˢ (range 19)).filter (fun p => p.1 + p.2 < 19), F p := by
      rw [Finset.sum_sigma']
      refine sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · rintro ⟨n,i⟩ h
        simp only [mem_sigma, mem_range, mem_filter, mem_product] at h ⊢
        omega
      · rintro ⟨n,i⟩ h ⟨m,j⟩ k e
        simp only [mem_sigma, mem_range, Prod.mk.injEq] at h k e
        have : n = m := by omega
        have : i = j := by omega
        subst m
        subst j
        rfl
      · rintro ⟨i,j⟩ h
        simp only [mem_filter, mem_product, mem_range] at h
        exact ⟨⟨i+j,i⟩, by simp only [mem_sigma, mem_range]; omega,
          by simp⟩
      · intro p _
        rfl
    _ = ∑ p ∈ (range 19) ×ˢ (range 19), F p := by
      refine sum_subset (filter_subset _ _) fun p hp h => ?_
      have he : 19 ≤ p.1 + p.2 := le_of_not_gt fun lt => h (mem_filter.mpr ⟨hp, lt⟩)
      have hz : q ^ (p.1 + p.2) = 0 := pow_eq_zero_of_le he hq
      dsimp [F]
      rw [mul_mul_mul_comm, ← pow_add, hz, mul_zero]
    _ = _ := by
      unfold eval
      rw [sum_product, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]

end Q494.Eta.Theta24Cert
