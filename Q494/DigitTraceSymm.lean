import Mathlib

namespace Q494.Modular
open Filter Polynomial
open scoped Topology

theorem digit_symm_limit {ι J : Type*} [Fintype J] {l : Filter ι}
    (g : ι → Option J → ℂ) (b : ι → ℂ) (hb : Tendsto b l (𝓝 0))
    (hn : Tendsto (fun z => b z * g z none) l (𝓝 1))
    (hs : ∀ j, Tendsto (fun z => g z (some j)) l (𝓝 0)) (k : ℕ) :
    ∃ c : ℂ, Tendsto (fun z => b z *
      (∏ i : Option J, (Polynomial.X - Polynomial.C (g z i))).coeff k) l (𝓝 c) := by
  classical
  have h (s : Finset J) (n : ℕ) : ∃ c : ℂ, Tendsto
      (fun z => (∏ j ∈ s, (X - C (g z (some j)))).coeff n) l (𝓝 c) := by
    induction s using Finset.induction_on generalizing n with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨_, tendsto_const_nhds⟩
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj, sub_mul, coeff_sub, coeff_C_mul]
      obtain ⟨c,hc⟩ := ih n
      cases n with
      | zero =>
        simp only [coeff_X_mul_zero]
        exact ⟨_, tendsto_const_nhds.sub ((hs j).mul hc)⟩
      | succ n =>
        simp only [coeff_X_mul]
        obtain ⟨d,hd⟩ := ih n
        exact ⟨_, hd.sub ((hs j).mul hc)⟩
  obtain ⟨c,hc⟩ := h Finset.univ k
  simp only [Fintype.prod_option, sub_mul, coeff_sub, coeff_C_mul, mul_sub, ← mul_assoc]
  cases k with
  | zero =>
    simp only [coeff_X_mul_zero, mul_zero]
    exact ⟨_, tendsto_const_nhds.sub (hn.mul hc)⟩
  | succ k =>
    simp only [coeff_X_mul]
    obtain ⟨d,hd⟩ := h Finset.univ k
    exact ⟨_, (hb.mul hd).sub (hn.mul hc)⟩

end Q494.Modular
