import Mathlib

namespace Q494

variable {R : Type*} [CommRing R]

def franelP (n s : R) : R :=
  -(n-1)^3 * (n^3 + 4*n^2*s + 10*n*s^2 + 20*s^3) +
    (4*n-3)*s^4*(10-6*n-4*s)

set_option maxHeartbeats 1500000 in
theorem franelP_identity (n s : R) :
    s^4 * franelP n (s-1) - (n-s)^4 * franelP n s =
    n^7*(n-1)^3 - 2*(2*n-1)*(3*n^2-3*n+1)*s^4*(n-1)^3 -
      4*(4*n-5)*(4*n-3)*s^4*(s-1)^4 := by
  unfold franelP
  ring

private theorem franelP_step (n j a b c d : R)
    (h : (j+1)*d = (n-j)*a) (h₁ : n*b = (n-j)*a)
    (h₂ : (n-1)*c = (n-j-1)*b) :
    ((j+1)*d)^4 * franelP n (n-j-1) - (j*a)^4 * franelP n (n-j) =
    n^4*(n-1)^3 * (n^3*a^4 - 2*(2*n-1)*(3*n^2-3*n+1)*b^4 -
      4*(n-1)*(4*n-5)*(4*n-3)*c^4) := by
  have h₃ : n*((n-1)*c) = (n-j-1)*((n-j)*a) := by
    rw [h₂, mul_left_comm n (n-j-1), h₁]
  have h₄ := franelP_identity n (n-j)
  rw [sub_sub_cancel] at h₄
  rw [h, mul_pow, mul_pow j a]
  calc
    _ = ((n-j)^4 * franelP n (n-j-1) - j^4 * franelP n (n-j)) * a^4 := by ring
    _ = n^7*(n-1)^3*a^4 - 2*(2*n-1)*(3*n^2-3*n+1)*((n-j)*a)^4*(n-1)^3 -
          4*(4*n-5)*(4*n-3)*((n-j-1)*((n-j)*a))^4 := by rw [h₄]; ring
    _ = _ := by rw [← h₃, ← h₁]; ring

theorem franelP_sum (n : R) (N : ℕ) (a b c : ℕ → R)
    (h : ∀ j ≤ N, ((j : R)+1)*a (j+1) = (n-j)*a j)
    (h₁ : ∀ j ≤ N, n*b j = (n-j)*a j)
    (h₂ : ∀ j ≤ N, (n-1)*c j = (n-j-1)*b j) :
    n^4*(n-1)^3 * (n^3*(∑ j ∈ Finset.range (N+1), a j ^ 4) -
      2*(2*n-1)*(3*n^2-3*n+1)*(∑ j ∈ Finset.range (N+1), b j ^ 4) -
      4*(n-1)*(4*n-5)*(4*n-3)*(∑ j ∈ Finset.range (N+1), c j ^ 4)) =
    (((N : R)+1)*a (N+1))^4 * franelP n (n-N-1) := by
  let F (j : ℕ) := ((j : R)*a j)^4 * franelP n (n-j)
  calc
    _ = ∑ j ∈ Finset.range (N+1), (F (j+1) - F j) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      dsimp only [F]
      rw [Nat.cast_succ, ← sub_sub]
      exact (franelP_step n j _ _ _ _ (h j hj') (h₁ j hj') (h₂ j hj')).symm
    _ = _ := by
      rw [Finset.sum_range_sub]
      simp [F, ← sub_sub]

end Q494
