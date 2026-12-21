import VerticalIntegral

open Set Filter Complex
open scoped Topology
namespace FujiiPaper

theorem small_shift_zero_sum_limit (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r u y : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : 0 ≤ u) (hu' : u ≤ 1/8) (hy : 0 ≤ y) :
    let f := shiftedKernelIntegrand kernel a r u y
    ∃ (H : ℕ → ℝ) (S : ℕ → Finset ℂ), Tendsto H atTop atTop ∧
      (∀ n p, p ∈ S n ↔ 1/4 ≤ p.re ∧ p.re ≤ 2 ∧ |p.im| ≤ H n ∧ dirichletBeta (p+u) = 0) ∧
      Tendsto (fun n => (2*(Real.pi:ℂ)*I)*∑ p ∈ S n, -(betaMultiplicity (p+u) : ℂ) *
          (mellin (fun t => (kernel.K a r t : ℂ)) p * Complex.exp (p*y))) atTop
        (𝓝 (I*(∫ v : ℝ, f (2+v*I)) - I*(∫ v : ℝ, f (1/4+v*I)))) := by
  intro f
  obtain ⟨H,S,ht,hs,he⟩ := small_shift_truncations kernel hRH ha hr hu hu' hy
  refine ⟨H,S,ht,hs,?_⟩
  have hR := shiftedKernel_vertical_limit kernel hRH (u := u) (x := 2) y ha hr (by norm_num)
    (by linarith) (by linarith) ht
  have hL := shiftedKernel_vertical_limit kernel hRH (u := u) (x := 1/4) y ha hr (by norm_num)
    (by linarith) (by linarith) ht
  dsimp only at hR hL
  have h := (((hR.const_mul I).sub (hL.const_mul I)).sub he)
  simpa only [Complex.ofReal_ofNat,Complex.ofReal_div,Complex.ofReal_one,sub_zero,sub_sub_cancel,f] using h

theorem large_shift_integral_eq (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r u y : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : 1/8 ≤ u) (hy : 0 ≤ y) :
    let f := shiftedKernelIntegrand kernel a r u y
    (∫ v : ℝ, f (2+v*I)) = ∫ v : ℝ, f (7/16+v*I) := by
  intro f
  obtain ⟨C,_,hh⟩ := kernel_horizontal_bound kernel hRH ha le_rfl (r₁ := r) hr
  let T := fun n : ℕ => (n:ℝ)+2
  have hT (n : ℕ) : 2 ≤ T n := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose H hH _ hb using fun n : ℕ => hh (T n) (hT n)
  have htop : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ht : Tendsto H atTop atTop := tendsto_atTop_mono (fun n => (hH n).1.le)
    (htop.atTop_add (tendsto_const_nhds (x := -(1/2:ℝ))))
  let side := fun v : ℝ => ∫ x : ℝ in (7/16)..2, f (x+v*I)
  have hside (V : ℕ → ℝ) (hv : ∀ n, V n = H n ∨ V n = -H n) :
      Tendsto (fun n => side (V n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => C/(T n)^2*Real.exp (2*y)*(2-7/16)) ?_ ?_
    · intro n
      simpa only [side,f,shiftedKernelIntegrand,Complex.mk_eq_add_mul_I] using
        hb n (V n) (7/16) u a r y (hv n) (by norm_num) (by norm_num) (by linarith)
          le_rfl le_rfl le_rfl le_rfl hy
    · have hd : Tendsto (fun n => C/(T n)^2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp htop)
      convert (hd.mul_const (Real.exp (2*y))).mul_const (2-7/16 : ℝ) using 1 <;> norm_num
  have hR := shiftedKernel_vertical_limit kernel hRH (u := u) (x := 2) y ha hr (by norm_num)
    (by linarith) (by linarith) ht
  have hL := shiftedKernel_vertical_limit kernel hRH (u := u) (x := 7/16) y ha hr (by norm_num)
    (by linarith) (by linarith) ht
  dsimp only at hR hL
  have h := ((((hside (fun n => -H n) (fun _ => Or.inr rfl)).sub
    (hside H (fun _ => Or.inl rfl))).add (hR.const_mul I)).sub (hL.const_mul I))
  have he (n : ℕ) := shiftedKernel_rectangle_no_poles kernel hRH (y := y) ha hr hu (H n)
  simp only [smul_eq_mul] at he
  simp only [side,f,Complex.ofReal_ofNat,Complex.ofReal_div,zero_sub,sub_zero,zero_add] at h
  have h0 := tendsto_nhds_unique h (tendsto_const_nhds.congr (fun n => (he n).symm))
  exact mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp h0)

end FujiiPaper
