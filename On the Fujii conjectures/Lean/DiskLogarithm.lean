import BetaRegularPart
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.SmoothSeries

open Set Filter Metric
open scoped Topology
namespace FujiiPaper
noncomputable section

theorem disk_primitive {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball c r)) :
    ∃ F : ℂ → ℂ, F c = 0 ∧ ∀ z ∈ ball c r, HasDerivAt F (f z) z := by
  let a := fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f c)
  let p := fun (n : ℕ) (z : ℂ) => a n / (n+1:ℂ) * (z-c)^(n+1)
  refine ⟨fun z => ∑' n, p n z, by simp [p], ?_⟩
  intro z hz
  obtain ⟨R,hzR,hR⟩ := exists_between (mem_ball.mp hz)
  have hpos : 0 < R := (dist_nonneg).trans_lt hzR
  have hpoint : c+(R:ℂ) ∈ ball c r := by simpa [mem_ball, dist_eq_norm, Complex.norm_of_nonneg hpos.le, abs_of_pos hpos] using hR
  have hsum : Summable (fun n => ‖a n‖ * R^n) := by
    have h := (Complex.hasSum_taylorSeries_on_ball hf hpoint).summable.norm
    apply h.congr
    intro n
    simp [a, norm_mul, norm_pow, smul_eq_mul, abs_of_pos hpos, mul_assoc, mul_comm, mul_left_comm]
  have hder (n : ℕ) (y : ℂ) : HasDerivAt (p n) (a n*(y-c)^n) y := by
    have h := (((hasDerivAt_id y).sub_const c).pow (n+1)).const_mul (a n / (n+1:ℂ))
    convert h using 1
    simp only [Nat.add_sub_cancel, Nat.cast_succ, id_eq, mul_one]
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hn] <;> ring
  have hs := hasDerivAt_tsum_of_isPreconnected hsum isOpen_ball (convex_ball c R).isPreconnected
    (fun n y _ => hder n y) (fun n y hy => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt (mem_ball_iff_norm.mp hy)) n)
        (norm_nonneg _)) (mem_ball_self hpos) (by simpa [p] using (summable_zero : Summable (fun _ : ℕ => (0:ℂ)))) (mem_ball.mpr hzR)
  simpa only [a, Complex.taylorSeries_eq_on_ball' hz hf] using hs

/-- A normalized analytic logarithm on a zero-free disk. Its real part
is exactly the variation of the logarithm of the modulus from the centre. -/
theorem disk_logarithm {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (hn : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ F : ℂ → ℂ, F c = 0 ∧ ∀ z ∈ ball c r,
      HasDerivAt F (deriv g z / g z) z ∧ Complex.exp (F z) = g z / g c ∧
        (F z).re = Real.log ‖g z‖ - Real.log ‖g c‖ := by
  have hc := hn c (mem_ball_self hr)
  have hg' := hg.deriv isOpen_ball
  obtain ⟨F,hFc,hF⟩ := disk_primitive (hg'.div hg hn)
  have hquot (z : ℂ) (hz : z ∈ ball c r) :
      HasDerivAt (fun w => Complex.exp (F w)/g w) 0 z := by
    have hd := ((hF z hz).cexp).div
      ((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt) (hn z hz)
    convert hd using 1
    simp only [Pi.div_apply, Pi.mul_apply] at *
    field_simp [hn z hz] <;> ring
  have he := isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected
    (fun z hz => (hquot z hz).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (1/g c)) (fun z hz => by rw [(hquot z hz).deriv, deriv_const])
    (mem_ball_self hr) (by simp [hFc])
  refine ⟨F,hFc,fun z hz => ⟨hF z hz, ?_⟩⟩
  have hh := he hz
  change Complex.exp (F z) / g z = 1 / g c at hh
  have hx : Complex.exp (F z) = g z / g c := by
    field_simp [hn z hz,hc] at hh ⊢
    exact hh
  refine ⟨hx, ?_⟩
  have hnrm := congrArg norm hx
  rw [Complex.norm_exp, norm_div] at hnrm
  rw [← Real.log_div (norm_ne_zero_iff.mpr (hn z hz)) (norm_ne_zero_iff.mpr hc), ← hnrm, Real.log_exp]

theorem zero_free_disk_log_derivative_bound {g : ℂ → ℂ} {c : ℂ} {r M : ℝ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball c r))
    (hn : ∀ z ∈ ball c r, g z ≠ 0) (hb : ∀ z ∈ ball c r, ‖g z‖ < M) :
    ‖deriv g c / g c‖ ≤ 2*(Real.log M-Real.log ‖g c‖)/r := by
  obtain ⟨F,hFc,hF⟩ := disk_logarithm hr hg hn
  have hd := disk_real_part_deriv_bound (F := F) hr
    (fun z hz => (hF z hz).1.differentiableAt.differentiableWithinAt)
    (A := Real.log M-Real.log ‖g c‖) (fun z hz => by
      rw [(hF z hz).2.2]
      exact sub_lt_sub_right (Real.log_lt_log (norm_pos_iff.mpr (hn z hz)) (hb z hz)) _)
  simpa only [(hF c (mem_ball_self hr)).1.deriv, hFc, Complex.zero_re, sub_zero] using hd

/-- The logarithmic derivative on an entire smaller disk is controlled by
the modulus at the original centre and the outer-disk upper bound. -/
theorem zero_free_disk_interior_bound {g : ℂ → ℂ} {c z : ℂ} {r t M : ℝ}
    (ht : 0 ≤ t) (htr : t < r) (hz : dist z c ≤ t)
    (hg : DifferentiableOn ℂ g (ball c r)) (hn : ∀ w ∈ ball c r, g w ≠ 0)
    (hb : ∀ w ∈ ball c r, ‖g w‖ < M) :
    ‖deriv g z / g z‖ ≤ 2*((r+t)/(r-t))*(Real.log M-Real.log ‖g c‖)/(r-t) := by
  have hr := ht.trans_lt htr
  obtain ⟨F,hFc,hF⟩ := disk_logarithm hr hg hn
  let B := Real.log M - Real.log ‖g c‖
  have hB : 0 < B := sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr (hn c (mem_ball_self hr))) (hb c (mem_ball_self hr)))
  have hf : DifferentiableOn ℂ F (ball c r) :=
    fun w hw => (hF w hw).1.differentiableAt.differentiableWithinAt
  have hu (w : ℂ) (hw : w ∈ ball c r) : (F w).re < B := by
    rw [(hF w hw).2.2]
    exact sub_lt_sub_right (Real.log_lt_log (norm_pos_iff.mpr (hn w hw)) (hb w hw)) _
  let G := fun w => F w / ((2*B:ℝ)-F w)
  have hsmall (w : ℂ) (hw : w ∈ ball c r) : ‖F w‖ < ‖((2*B:ℝ):ℂ)-F w‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_sub]
    nlinarith only [mul_pos hB (sub_pos.mpr (hu w hw))]
  have hden w hw := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hsmall w hw))
  have hG : DifferentiableOn ℂ G (ball c r) := hf.div ((differentiableOn_const _).sub hf) hden
  have hGc : G c = 0 := by simp [G,hFc]
  have hmap : MapsTo G (ball c r) (ball (G c) 1) := by
    rw [hGc]
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_div _ _).trans_lt ((div_lt_one (norm_pos_iff.mpr (hden w hw))).mpr (hsmall w hw))
  have hzin : z ∈ ball c r := mem_ball.mpr (hz.trans_lt htr)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hG (hmap.mono_right Metric.ball_subset_closedBall) hzin
  rw [hGc, dist_zero_right] at h
  change ‖F z / _‖ ≤ _ at h
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hden z hzin))] at h
  have h₁ := norm_sub_le ((2*B:ℝ):ℂ) (F z)
  rw [Complex.norm_of_nonneg (by positivity : 0 ≤ 2*B)] at h₁
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1/r)) h₁
    (norm_nonneg _) (by positivity : 0 ≤ 1/r*t)
  have h₃ := h.trans h₂
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hr] at h₃
  have hsub : ball z (r-t) ⊆ ball c r := by
    intro w hw
    exact mem_ball.mpr ((dist_triangle w z c).trans_lt (by linarith [mem_ball.mp hw]))
  have hder := disk_real_part_deriv_bound (F := F) (sub_pos.mpr htr) (hf.mono hsub)
    (fun w hw => hu w (hsub hw))
  rw [(hF z hzin).1.deriv] at hder
  apply hder.trans
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr htr.le)
  change 2*(B-(F z).re) ≤ 2*((r+t)/(r-t))*B
  have hneg := (abs_le.mp (Complex.abs_re_le_norm (F z))).1
  rw [show 2*((r+t)/(r-t))*B = (2*(r+t)*B)/(r-t) by ring, le_div_iff₀ (sub_pos.mpr htr)]
  nlinarith only [h₃, mul_nonneg (show 0 ≤ (F z).re + ‖F z‖ by linarith)
    (sub_nonneg.mpr htr.le)]

end
end FujiiPaper
