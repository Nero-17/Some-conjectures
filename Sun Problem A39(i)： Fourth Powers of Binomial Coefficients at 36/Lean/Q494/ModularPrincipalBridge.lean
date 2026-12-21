import Q494.ModularPrincipalCusps

namespace Q494

theorem principal_matrix (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ, δ ∈ CongruenceSubgroup.Gamma0 10 ∧
      ∃ W : Matrix (Fin 2) (Fin 2) ℤ,
        (W = 1 ∨ W = !![0,-1;10,0] ∨ W = !![5,-3;10,-5] ∨ W = !![4,-1;10,-2]) ∧
        (W * δ.val * γ.val) 1 0 = 0 := by
  have h := γ.property
  change γ.val.det = 1 at h
  rw [Matrix.det_fin_two] at h
  obtain ⟨r,s,t,u,hd,ht,hc⟩ :=
    principal_entries (γ.val 0 0) (γ.val 0 1) (γ.val 1 0) (γ.val 1 1) h
  let δ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![r,s;t,u], by simp [Matrix.det_fin_two, hd]⟩
  refine ⟨δ, ?_, ?_⟩
  · change (t : ZMod 10) = 0
    obtain ⟨k,hk⟩ := ht
    rw [hk, Int.cast_mul]
    have hz : ((10 : ℤ) : ZMod 10) = 0 := by decide
    rw [hz, zero_mul]
  · rcases hc with e | e | e | e
    · refine ⟨1, Or.inl rfl, ?_⟩
      simpa [δ, Matrix.mul_apply, Fin.sum_univ_two] using e
    · refine ⟨!![0,-1;10,0], Or.inr (Or.inl rfl), ?_⟩
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change 10 * (r * γ.val 0 0 + s * γ.val 1 0) + 0 * (t * γ.val 0 0 + u * γ.val 1 0) = 0
      rw [e]; ring
    · refine ⟨!![5,-3;10,-5], Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change 10 * (r * γ.val 0 0 + s * γ.val 1 0) + (-5) * (t * γ.val 0 0 + u * γ.val 1 0) = 0
      linear_combination e
    · refine ⟨!![4,-1;10,-2], Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change 10 * (r * γ.val 0 0 + s * γ.val 1 0) + (-2) * (t * γ.val 0 0 + u * γ.val 1 0) = 0
      linear_combination e

end Q494
