import Q494.PJetHarm
import Q494.PRecurrence

namespace Q494

noncomputable def franelG (n : ℕ) : ℚ :=
  4 * ∑ j ∈ Finset.range (n+1), (n.choose j : ℚ)^4 *
    (harmonic n - harmonic (n-j))

private theorem jet_fourth_coords (x : FJet) :
    x ^ 4 = (⟨x.fst ^ 4, 4 * x.fst ^ 3 * x.snd⟩ : FJet) := by
  have sq (y : FJet) :
      y ^ 2 = (⟨y.fst * y.fst, y.fst * y.snd + y.snd * y.fst⟩ : FJet) := by
    rw [pow_two]
    rfl
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, sq (x ^ 2), sq x]
  ext <;> dsimp <;> ring

theorem jet_excess (n j : ℕ) (h : n < j) :
    jetChoose (jetX n) j ^ 4 = 0 := by
  rw [jet_fourth_coords, jetChoose_fst, Nat.choose_eq_zero_of_lt h]
  simp
  <;> rfl

private theorem jet_sum_coords (f g : ℕ → ℚ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (⟨f j, g j⟩ : FJet)) =
      (⟨∑ j ∈ Finset.range k, f j, ∑ j ∈ Finset.range k, g j⟩ : FJet) := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; rfl
  | succ k ih => simp only [Finset.sum_range_succ, ih]; rfl

theorem jet_sum (n N : ℕ) (h : n ≤ N) :
    (∑ j ∈ Finset.range (N+1), jetChoose (jetX n) j ^ 4) =
      (⟨(franelFourth n : ℚ), franelG n⟩ : FJet) := by
  have trim := Finset.sum_subset (f := fun j => jetChoose (jetX n) j ^ 4)
    (Finset.range_mono (show n+1 ≤ N+1 by omega))
    (fun j _ hj => jet_excess n j (by simp only [Finset.mem_range] at hj; omega))
  rw [← trim]
  unfold franelFourth franelG
  push_cast
  rw [Finset.mul_sum, ← jet_sum_coords]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [jet_fourth_coords, jetChoose_fst, jetChoose_snd n j hjn]
  congr 1
  ring

end Q494
