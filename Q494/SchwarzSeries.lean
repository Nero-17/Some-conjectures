import Q494.PJetRec

namespace Q494

variable {K : Type*} [Field K] [CharZero K]

structure SchwarzRec (f g : ℕ → K) : Prop where
  first : f 1 - 2*f 0 = 0
  logFirst : g 1 + 3*f 1 - 2*g 0 - 10*f 0 = 0
  ordinary (n : ℕ) :
    ((n : K)+2)^3 * f (n+2) -
      2*(2*((n : K)+2)-1)*(3*((n : K)+2)^2-3*((n : K)+2)+1) * f (n+1) -
      4*((n : K)+1)*(4*((n : K)+2)-5)*(4*((n : K)+2)-3)*f n = 0
  logarithmic (n : ℕ) :
    ((n : K)+2)^3 * g (n+2) + 3*((n : K)+2)^2 * f (n+2) -
      2*(2*((n : K)+2)-1)*(3*((n : K)+2)^2-3*((n : K)+2)+1) * g (n+1) -
      2*(18*((n : K)+2)^2-18*((n : K)+2)+5) * f (n+1) -
      4*((n : K)+1)*(4*((n : K)+2)-5)*(4*((n : K)+2)-3)*g n -
      4*(48*((n : K)+2)^2-96*((n : K)+2)+47)*f n = 0

theorem schwarz_series_unique (f g : ℕ → K) (hf : f 0 = 1) (hg : g 0 = 0)
    (h : SchwarzRec f g) :
    (∀ n, f n = (franelFourth n : K)) ∧ (∀ n, g n = (franelG n : K)) := by
  have h1 : f 1 = 2 := by
    have e := h.first
    rw [hf] at e
    linear_combination e
  have h2 : g 1 = 4 := by
    have e := h.logFirst
    rw [hf, hg, h1] at e
    linear_combination e
  have nz (n : ℕ) : ((n : K)+2)^3 ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (show n + 2 ≠ 0 by omega)
  have hf' (n : ℕ) : f n = (franelFourth n : K) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [hf, franelFourth_initial.1]
    | one => norm_num [h1, franelFourth_initial.2]
    | more n ih0 ih1 =>
      have e := h.ordinary n
      rw [ih0, ih1] at e
      have r := congrArg (fun z : ℤ => (z : K)) (franelFourth_recurrence n)
      push_cast at r
      apply mul_left_cancel₀ (nz n)
      linear_combination e - r
  refine ⟨hf', ?_⟩
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [hg, franelG_initial.1]
  | one => norm_num [h2, franelG_initial.2]
  | more n ih0 ih1 =>
    have e := h.logarithmic n
    rw [ih0, ih1, hf' n, hf' (n+1), hf' (n+2)] at e
    have r := congrArg (fun z : ℚ => (z : K)) (franelG_recurrence n)
    push_cast at r
    apply mul_left_cancel₀ (nz n)
    linear_combination e - r

end Q494
