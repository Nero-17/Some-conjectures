import Q494.T1

namespace Q494
open Finset

theorem triangle_reflection {M : Type*} [AddCommMonoid M] (p : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ range p, ∑ j ∈ range (k+1), f k j) =
    ∑ n ∈ range p, ∑ l ∈ range (n+1), f (p-1-n+l) (p-1-n) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨p-1-x.2, x.1-x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k,j⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    constructor <;> omega
  · rintro ⟨k,j⟩ h ⟨k',j'⟩ h' e
    simp only [mem_sigma, mem_range] at h h'
    have e₁ : p-1-j = p-1-j' := congrArg Sigma.fst e
    have e₂ : k-j = k'-j' := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) e
    have : k = k' := by omega
    have : j = j' := by omega
    subst k'
    subst j'
    rfl
  · rintro ⟨n,l⟩ h
    simp only [mem_sigma, mem_range] at h
    refine ⟨⟨p-1-n+l,p-1-n⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]
      constructor <;> omega
    · have hn : p-1-(p-1-n) = n := by omega
      have hl : p-1-n+l-(p-1-n) = l := by omega
      change (⟨p-1-(p-1-n),p-1-n+l-(p-1-n)⟩ : Σ _ : ℕ, ℕ) = ⟨n,l⟩
      rw [hn, hl]
  · rintro ⟨k,j⟩ h
    simp only [mem_sigma, mem_range] at h
    change f k j = f (p-1-(p-1-j)+(k-j)) (p-1-(p-1-j))
    congr 1 <;> omega

theorem U_reflection (p : ℕ) :
    U p = ∑ n ∈ range p, ∑ l ∈ range (n+1),
      (Nat.choose (p-1-n+l) (p-1-n) : ℤ)^4 * 36^(p-1-n) := by
  exact triangle_reflection p (fun k j => (Nat.choose k j : ℤ)^4 * 36^j)

theorem V_reflection (p : ℕ) :
    V p = ∑ n ∈ range p, ∑ l ∈ range (n+1),
      (8 * (p : ℤ) - (4*n+1) - 4*((n : ℤ)-2*l)) *
      ((Nat.choose (p-1-n+l) (p-1-n) : ℤ)^4 * 36^(p-1-n)) := by
  unfold V S
  simp_rw [Finset.mul_sum]
  rw [triangle_reflection]
  refine sum_congr rfl fun n hn => sum_congr rfl fun l _ => ?_
  have h : p-1-n+l+n+1 = p+l := by
    simp only [mem_range] at hn
    omega
  have hz : ((p-1-n+l : ℕ) : ℤ) + n + 1 = (p : ℤ) + l := by exact_mod_cast h
  congr 1
  linarith

end Q494
