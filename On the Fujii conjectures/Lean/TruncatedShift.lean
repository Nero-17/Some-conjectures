import FiniteShift

open Set Filter Complex
open scoped Topology
namespace FujiiPaper

/-- The finite zero sum and the two truncated vertical integrals use the
same exhaustion. Their difference tends to zero. -/
theorem small_shift_truncations (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r u y : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : 0 ≤ u) (hu' : u ≤ 1/8) (hy : 0 ≤ y) :
    let f := shiftedKernelIntegrand kernel a r u y
    ∃ (H : ℕ → ℝ) (S : ℕ → Finset ℂ), Tendsto H atTop atTop ∧
      (∀ n p, p ∈ S n ↔ 1/4 ≤ p.re ∧ p.re ≤ 2 ∧ |p.im| ≤ H n ∧ dirichletBeta (p+u) = 0) ∧
      Tendsto (fun n =>
        I*(∫ v : ℝ in -H n..H n, f (2+v*I)) - I*(∫ v : ℝ in -H n..H n, f (1/4+v*I)) -
        (2*(Real.pi:ℂ)*I)*∑ p ∈ S n, -(betaMultiplicity (p+u) : ℂ) *
          (mellin (fun t => (kernel.K a r t : ℂ)) p * Complex.exp (p*y))) atTop (𝓝 0) := by
  classical
  intro f
  obtain ⟨C,hC,hh⟩ := kernel_horizontal_bound kernel hRH ha le_rfl (r₁ := r) hr
  let T := fun n : ℕ => (n:ℝ)+2
  have hT (n : ℕ) : 2 ≤ T n := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose H hH hn hb using fun n : ℕ => hh (T n) (hT n)
  have htop : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hHt : Tendsto H atTop atTop := tendsto_atTop_mono (fun n => (hH n).1.le)
    (htop.atTop_add (tendsto_const_nhds (x := -(1/2:ℝ))))
  have hpos (n : ℕ) : 0 < H n := lt_trans (sub_pos.mpr ((by norm_num : (1/2:ℝ)<2).trans_le (hT n))) (hH n).1
  choose S hS hEq using fun n => kernel_small_shift_rectangle kernel hRH ha hr hu hu' (hpos n) y (hn n)
  refine ⟨H,S,hHt,hS,?_⟩
  let side := fun v : ℝ => ∫ x : ℝ in (1/4)..2, f (x+v*I)
  have hside (n : ℕ) (v : ℝ) (hv : v = H n ∨ v = -H n) :
      ‖side v‖ ≤ C/(T n)^2*Real.exp (2*y)*(2-1/4) := by
    simpa only [side,f,shiftedKernelIntegrand,Complex.mk_eq_add_mul_I] using
      hb n v (1/4) u a r y hv le_rfl (by norm_num) hu le_rfl le_rfl le_rfl le_rfl hy
  have hsmall (V : ℕ → ℝ) (hv : ∀ n, V n = H n ∨ V n = -H n) :
      Tendsto (fun n => side (V n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => hside n (V n) (hv n))
    have hdiv : Tendsto (fun n => C/(T n)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp htop)
    convert (hdiv.mul_const (Real.exp (2*y))).mul_const (2-1/4 : ℝ) using 1 <;> norm_num
  have hlim := (hsmall H (fun _ => Or.inl rfl)).sub
    (hsmall (fun n => -H n) (fun _ => Or.inr rfl))
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards with n
  have e := hEq n
  change side (-H n) - side (H n) + _ - _ = _ at e
  push_cast at e
  dsimp only [f] at *
  linear_combination -e

end FujiiPaper
