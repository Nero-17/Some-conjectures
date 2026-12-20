import Mathlib

namespace Q494.Modular

variable {K : Type*} [Field K]

/-- The nonzero row of the reduction of the representative. -/
def repKernel : Option K → K → K → Prop
  | none, _, y => y = 0
  | some j, x, y => x + j * y = 0

private theorem kernel_ext {i j : Option K}
    (h : ∀ x y, repKernel i x y ↔ repKernel j x y) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b => simpa [repKernel] using h 1 0
  | some a =>
    cases j with
    | none => simpa [repKernel] using h 1 0
    | some b =>
      have e : -a + b = 0 := by
        simpa [repKernel] using (h (-a) 1).mp (by simp [repKernel])
      exact congrArg some (by linear_combination -e)

private theorem rowKernel (u v : K) (hne : u ≠ 0 ∨ v ≠ 0) :
    ∃ j : Option K, ∀ x y : K, repKernel j x y ↔ u*x + v*y = 0 := by
  by_cases hu : u = 0
  · have hv := hne.resolve_left (not_not.mpr hu)
    exact ⟨none, by intros; simp [repKernel, hu, hv]⟩
  refine ⟨some (v/u), fun x y => ?_⟩
  have e : u * (x + v / u * y) = u*x + v*y := by field_simp <;> ring
  rw [← e, mul_eq_zero]
  simp [repKernel, hu]

theorem kernelPermutation [Finite K] (a b c d : K) (hd : a*d - b*c ≠ 0) :
    ∃! σ : Equiv.Perm (Option K), ∀ i x y,
      repKernel (σ i) x y ↔ repKernel i (a*x+b*y) (c*x+d*y) := by
  have ex : ∀ i : Option K, ∃ j : Option K, ∀ x y,
      repKernel j x y ↔ repKernel i (a*x+b*y) (c*x+d*y) := by
    intro i
    cases i with
    | none =>
      apply rowKernel c d
      by_contra! h
      exact hd (by simp [h.1, h.2])
    | some r =>
      have hn : a+r*c ≠ 0 ∨ b+r*d ≠ 0 := by
        by_contra! h
        exact hd (by linear_combination d*h.1 - c*h.2)
      obtain ⟨j, hj⟩ := rowKernel _ _ hn
      refine ⟨j, fun x y => ?_⟩
      rw [hj]
      change _ ↔ a*x+b*y+r*(c*x+d*y) = 0
      ring_nf
  choose f hf using ex
  have inv : ∀ x y : K, ∃ u v, a*u+b*v = x ∧ c*u+d*v = y := by
    intro x y
    refine ⟨(d*x-b*y)/(a*d-b*c), (a*y-c*x)/(a*d-b*c), ?_, ?_⟩ <;>
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd] <;> ring
  have inj : Function.Injective f := by
    intro i j hij
    apply kernel_ext
    intro x y
    obtain ⟨u,v,hu,hv⟩ := inv x y
    rw [← hu, ← hv, ← hf i, ← hf j, hij]
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨σ, hf, ?_⟩
  intro τ hτ
  apply Equiv.ext
  intro i
  exact kernel_ext fun x y => (hτ i x y).trans (hf i x y).symm

end Q494.Modular
