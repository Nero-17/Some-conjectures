import KernelHolomorphic
import DiskLogarithm
import HorizontalKernel

open Set Filter Metric
open scoped Topology
namespace FujiiPaper

/-- On a disk tangent to the imaginary axis, a single analytic logarithm
represents every positive order of the actual Mellin transform. -/
theorem kernel_branch_disk (kernel : MellinFamily) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (ball (c:ℂ) c) ∧
      (∀ z ∈ ball (c:ℂ) c, Complex.exp (W z) = Complex.Gamma (z/a)/a) ∧
      ∀ r : ℝ, 0 < r → ∀ z ∈ ball (c:ℂ) c,
        mellin (fun t => (kernel.K a r t : ℂ)) z = Complex.exp ((r:ℂ)*W z) := by
  let g := fun z : ℂ => Complex.Gamma (z/a)/a
  have hpos {z : ℂ} (hz : z ∈ ball (c:ℂ) c) : 0 < z.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (z-(c:ℂ)))).1
    change -‖z-(c:ℂ)‖ ≤ z.re-c at h
    have hb := mem_ball_iff_norm.mp hz
    linarith
  have harg {z : ℂ} (hz : z ∈ ball (c:ℂ) c) (m : ℕ) : z/(a:ℂ) ≠ -m := by
    intro e
    have h : 0 < (z/(a:ℂ)).re := by simpa [Complex.div_ofReal_re] using div_pos (hpos hz) ha
    rw [e] at h
    simp at h
    exact (not_lt_of_ge (Nat.cast_nonneg m)) h
  have hg : DifferentiableOn ℂ g (ball (c:ℂ) c) := fun z hz =>
    (((Complex.differentiableAt_Gamma _ (harg hz)).comp z (differentiableAt_id.div_const _)).div_const _).differentiableWithinAt
  have hn (z : ℂ) (hz : z ∈ ball (c:ℂ) c) : g z ≠ 0 :=
    div_ne_zero (Complex.Gamma_ne_zero (harg hz)) (by exact_mod_cast ha.ne' : (a:ℂ) ≠ 0)
  obtain ⟨F,hFc,hF⟩ := disk_logarithm hc hg hn
  let b := fun x : ℝ => Real.Gamma (x/a)/a
  have hb (x : ℝ) (hx : 0 < x) : 0 < b x := div_pos (Real.Gamma_pos_of_pos (div_pos hx ha)) ha
  have hreal (x : ℝ) : g x = (b x : ℂ) := by simp [g,b,← Complex.ofReal_div,Complex.Gamma_ofReal]
  let W := fun z : ℂ => F z + (Real.log (b c):ℂ)
  have hWA : AnalyticOnNhd ℂ W (ball (c:ℂ) c) :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      ((hF z hz).1.differentiableAt.add_const _).differentiableWithinAt) isOpen_ball
  have he (z : ℂ) (hz : z ∈ ball (c:ℂ) c) : Complex.exp (W z) = g z := by
    rw [show W z = _ from rfl,Complex.exp_add,(hF z hz).2.1,← Complex.ofReal_exp,
      Real.exp_log (hb c hc),← hreal,div_mul_cancel₀ _ (hn _ (mem_ball_self hc))]
  refine ⟨W,hWA,he,fun r hr => ?_⟩
  obtain ⟨M,hM,hm,hm'⟩ := kernel_mellin_analytic kernel ha hr
  have hMc : AnalyticOnNhd ℂ M (ball (c:ℂ) c) := hM.mono fun _ hz => hpos hz
  have hEc : AnalyticOnNhd ℂ (fun z => Complex.exp ((r:ℂ)*W z)) (ball (c:ℂ) c) :=
    fun z hz => ((analyticAt_const.mul (hWA z hz)).cexp)
  have hWc : (W c).im = 0 := by simp [W,hFc]
  have hc' := mem_ball_self (x := (c:ℂ)) hc
  have hcont := (Complex.continuous_im.continuousAt.comp ((hWA _ hc').continuousAt.comp
    (Complex.continuous_ofReal.continuousAt (x := c))))
  have hnear : ∀ᶠ x : ℝ in 𝓝 c, (x:ℂ) ∈ ball (c:ℂ) c :=
    Complex.continuous_ofReal.continuousAt (isOpen_ball.mem_nhds hc')
  have hband : ∀ᶠ x : ℝ in 𝓝 c, (W x).im ∈ Ioo (-Real.pi) Real.pi := by
    apply hcont
    apply Ioo_mem_nhds <;> simpa [Function.comp_def,hWc] using Real.pi_pos
  have hfreq : ∃ᶠ x : ℝ in 𝓝[≠] c, M x = Complex.exp ((r:ℂ)*W x) := by
    apply Filter.Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,mem_nhdsWithin_of_mem_nhds hband] with x hx hi
    have hx' : 0 < x := hpos hx
    have hw := Complex.log_exp hi.1 hi.2.le
    rw [he _ hx,hreal,← Complex.ofReal_log (hb x hx').le] at hw
    rw [hm x hx',← hw,← Complex.ofReal_mul,← Complex.ofReal_exp,Real.rpow_def_of_pos (hb x hx')]
    simp [b,mul_comm]
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hMc hEc (convex_ball _ _).isPreconnected hc'
  apply fun z hz => (hm' z (hpos hz)).symm.trans (hEq ?_ hz)
  rw [frequently_iff_seq_forall] at hfreq ⊢
  obtain ⟨xs,ht,hh⟩ := hfreq
  refine ⟨fun n => (xs n : ℂ),?_,hh⟩
  rw [tendsto_nhdsWithin_iff] at ht ⊢
  exact ⟨tendsto_ofReal_iff.mpr ht.1,by simpa using ht.2⟩

theorem kernel_branch_at (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    ∃ w : ℂ, Complex.exp w = Complex.Gamma (z/a)/a ∧ ∀ r : ℝ, 0 < r →
      mellin (fun t => (kernel.K a r t : ℂ)) z = Complex.exp ((r:ℂ)*w) := by
  let c := (Complex.normSq z+1)/(2*z.re)
  have hc : 0 < c := div_pos (by linarith [Complex.normSq_nonneg z]) (by positivity)
  have hcz : c*(2*z.re) = Complex.normSq z+1 := div_mul_cancel₀ _ (by positivity)
  have hball : z ∈ ball (c:ℂ) c := by
    rw [mem_ball_iff_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hc.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
    rw [Complex.normSq_apply] at hcz
    nlinarith only [hcz]
  obtain ⟨W,_,he,hm⟩ := kernel_branch_disk kernel ha hc
  exact ⟨W z,he z hball,fun r hr => hm r hr z hball⟩

theorem kernel_mellin_norm_exact (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {z : ℂ} (hz : 0 < z.re) :
    ‖mellin (fun t => (kernel.K a r t : ℂ)) z‖ = ‖Complex.Gamma (z/a)/a‖^r := by
  obtain ⟨w,he,hm⟩ := kernel_branch_at kernel ha hz
  rw [hm r hr,mellin_lift_norm,he]

/-- The horizontal bound holds for the transform of the physical density
itself, uniformly in the real order and nonnegative shift. -/
theorem kernel_horizontal_bound (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a₀ a₁ r₀ r₁ : ℝ} (ha : 0 < a₀) (ha' : a₀ ≤ a₁) (hr : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∃ H ∈ Ioo (T-1/2) (T+1/2),
      (∀ s : ℂ, 1/4 ≤ s.re → (s.im = H ∨ s.im = -H) → dirichletBeta s ≠ 0) ∧
      ∀ (v b u a r y : ℝ), (v = H ∨ v = -H) → 1/4 ≤ b → b ≤ 2 →
      0 ≤ u → a₀ ≤ a → a ≤ a₁ → r₀ ≤ r → r ≤ r₁ → 0 ≤ y →
      ‖∫ x in b..2, -(logDeriv dirichletBeta ((⟨x,v⟩ : ℂ)+u) *
        mellin (fun t => (kernel.K a r t : ℂ)) (⟨x,v⟩ : ℂ)) *
        Complex.exp ((⟨x,v⟩ : ℂ)*y)‖ ≤ C/T^2 * Real.exp (2*y) * (2-b) := by
  classical
  obtain ⟨C,hC,h⟩ := horizontal_mellin_integral_bound hRH ha ha' (r₁ := r₁) hr
  refine ⟨C,hC,fun T hT => ?_⟩
  obtain ⟨H,hH,hn,hh⟩ := h T hT
  refine ⟨H,hH,hn,fun v b u a r y hv hb hb' hu ha₀ ha₁ hr₀ hr₁ hy => ?_⟩
  have hex (x : ℝ) : ∃ w : ℂ, x ∈ Icc b 2 →
      Complex.exp w = Complex.Gamma ((⟨x,v⟩ : ℂ)/a)/a ∧
      mellin (fun t => (kernel.K a r t : ℂ)) (⟨x,v⟩ : ℂ) = Complex.exp ((r:ℂ)*w) := by
    by_cases hx : x ∈ Icc b 2
    · obtain ⟨w,he,hm⟩ := kernel_branch_at kernel (ha.trans_le ha₀) (z := ⟨x,v⟩)
        (by change 0 < x; linarith [hx.1])
      exact ⟨w,fun _ => ⟨he,hm r (hr.trans_le hr₀)⟩⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose w hw using hex
  have hbound := hh v b u a r y w hv hb hb' hu ha₀ ha₁ hr₀ hr₁ hy (fun x hx => (hw x hx).1)
  apply le_trans (le_of_eq (congrArg norm (intervalIntegral.integral_congr ?_))) hbound
  intro x hx
  rw [uIcc_of_le hb'] at hx
  simp only [(hw x hx).2]

end FujiiPaper
