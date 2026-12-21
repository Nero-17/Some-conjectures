import BetaStrip
import GammaVertical

open Set
namespace FujiiPaper

theorem beta_horizontal_half_lines (hRH : BetaCriticalLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ H ∈ Ioo (T-1/2) (T+1/2),
      ∀ s : ℂ, 1/4 ≤ s.re → (s.im = H ∨ s.im = -H) →
        dirichletBeta s ≠ 0 ∧
        ‖logDeriv dirichletBeta s‖ ≤ C*(1+Real.log (2+|T|))^2 := by
  obtain ⟨C,hC,hgood⟩ := beta_horizontal_contours hRH
  obtain ⟨D,hD,hright⟩ := beta_right_bounds
  refine ⟨max C D,hC.trans_le (le_max_left ..),fun T => ?_⟩
  obtain ⟨H,hi,hh⟩ := hgood T
  refine ⟨H,hi,fun s hs him => ?_⟩
  by_cases hx : s.re ≤ 2
  · obtain ⟨hn,hb⟩ := hh s hs hx him
    exact ⟨hn,hb.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))⟩
  have hs' : 1 < s.re := by linarith
  have hn : dirichletBeta s ≠ 0 := by
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    rw [dirichletBeta,ZMod.LFunction_eq_LSeries _ hs']
    exact χ.LSeries_ne_zero_of_one_lt_re hs'
  have hr := (hright s (by linarith)).2
  rw [neg_div,norm_neg] at hr
  have hp : (2:ℝ)^(2-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hl := Real.log_nonneg (show 1 ≤ 2+|T| by linarith [abs_nonneg T])
  refine ⟨hn,hr.trans ?_⟩
  calc
    _ ≤ D*1 := mul_le_mul_of_nonneg_left hp hD.le
    _ ≤ _ := mul_le_mul (le_max_right ..) (by nlinarith [sq_nonneg (Real.log (2+|T|))]) zero_le_one
      (hD.le.trans (le_max_right ..))

/-- One choice of heights works for all nonnegative shifts and for the
entire compact parameter box. After multiplication by the kernel, the
two horizontal half-line estimates give inverse-square decay. -/
theorem horizontal_kernel_product (hRH : BetaCriticalLine) {a₀ a₁ r₀ r₁ : ℝ}
    (ha : 0 < a₀) (ha' : a₀ ≤ a₁) (hr : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∃ H ∈ Ioo (T-1/2) (T+1/2),
      (∀ s : ℂ, 1/4 ≤ s.re → (s.im = H ∨ s.im = -H) → dirichletBeta s ≠ 0) ∧
      ∀ (s : ℂ) (u a r : ℝ) (w : ℂ), 1/4 ≤ s.re → s.re ≤ 2 →
      (s.im = H ∨ s.im = -H) → 0 ≤ u → a₀ ≤ a → a ≤ a₁ → r₀ ≤ r → r ≤ r₁ →
      Complex.exp w = Complex.Gamma (s/a)/a →
      T^2 * ‖logDeriv dirichletBeta (s+u) * Complex.exp ((r:ℂ)*w)‖ ≤ C := by
  obtain ⟨B,hB,hgood⟩ := beta_horizontal_half_lines hRH
  obtain ⟨D,hD,hkernel⟩ := mellin_rapid_decay_box 4 (l := 1/4) (u := 2)
    (by norm_num) (by norm_num) ha ha' (r₁ := r₁) hr
  refine ⟨144*B*D,by positivity,fun T hT => ?_⟩
  obtain ⟨H,hi,hh⟩ := hgood T
  refine ⟨H,hi,fun s hs him => (hh s hs him).1,fun s u a r w hs hs' him hu ha₀ ha₁ hr₀ hr₁ hw => ?_⟩
  have hpos : 1 ≤ H := by linarith [hi.1]
  have he : |s.im| = H := by rcases him with he|he <;> simp [he,abs_of_nonneg (by linarith : 0 ≤ H)]
  have hb := (hh (s+u) (by simp only [Complex.add_re,Complex.ofReal_re]; linarith)
    (by simpa using him)).2
  have hk := hkernel s a r w hs hs' ha₀ ha₁ hr₀ hr₁ (he ▸ hpos) hw
  rw [he] at hk
  rw [abs_of_nonneg (by linarith : 0 ≤ T)] at hb
  have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < 2+T)
  have hl' := Real.log_nonneg (by linarith : 1 ≤ 2+T)
  have hsq : (1+Real.log (2+T))^2 ≤ (3*H)^2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith [hi.1])
  have ht' : T^2 ≤ (2*H)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith [hi.1])
  rw [norm_mul]
  calc
    _ ≤ (2*H)^2 * ((B*(3*H)^2)*‖Complex.exp ((r:ℂ)*w)‖) := by
      gcongr
      exact hb.trans (mul_le_mul_of_nonneg_left hsq hB.le)
    _ = 36*B*(H^4*‖Complex.exp ((r:ℂ)*w)‖) := by ring
    _ ≤ 36*B*D := mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ _ := by nlinarith [mul_pos hB hD]

/-- The actual horizontal Mellin integrals, with the exponential factor.
The same heights work on both sides and for either left endpoint. -/
theorem horizontal_mellin_integral_bound (hRH : BetaCriticalLine) {a₀ a₁ r₀ r₁ : ℝ}
    (ha : 0 < a₀) (ha' : a₀ ≤ a₁) (hr : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∃ H ∈ Ioo (T-1/2) (T+1/2),
      (∀ s : ℂ, 1/4 ≤ s.re → (s.im = H ∨ s.im = -H) → dirichletBeta s ≠ 0) ∧
      ∀ (v b u a r y : ℝ) (w : ℝ → ℂ), (v = H ∨ v = -H) →
      1/4 ≤ b → b ≤ 2 → 0 ≤ u → a₀ ≤ a → a ≤ a₁ → r₀ ≤ r → r ≤ r₁ → 0 ≤ y →
      (∀ x ∈ Icc b 2, Complex.exp (w x) = Complex.Gamma ((⟨x,v⟩ : ℂ)/a)/a) →
      ‖∫ x in b..2, -(logDeriv dirichletBeta ((⟨x,v⟩ : ℂ)+u) *
        Complex.exp ((r:ℂ)*w x)) * Complex.exp ((⟨x,v⟩ : ℂ)*y)‖ ≤
        C/T^2 * Real.exp (2*y) * (2-b) := by
  obtain ⟨C,hC,hh⟩ := horizontal_kernel_product hRH ha ha' (r₁ := r₁) hr
  refine ⟨C,hC,fun T hT => ?_⟩
  obtain ⟨H,hH,hn,h⟩ := hh T hT
  refine ⟨H,hH,hn,fun v b u a r y w hv hb hb' hu ha₀ ha₁ hr₀ hr₁ hy hw => ?_⟩
  rw [← abs_of_nonneg (sub_nonneg.mpr hb')]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hb'] at hx
  have hmem : x ∈ Icc b 2 := ⟨hx.1.le,hx.2⟩
  have hp := h (⟨x,v⟩ : ℂ) u a r (w x) (hb.trans hmem.1) hmem.2 hv hu ha₀ ha₁ hr₀ hr₁ (hw x hmem)
  have ht : 0 < T^2 := sq_pos_of_pos (by linarith)
  rw [norm_mul,norm_neg,Complex.norm_exp]
  apply mul_le_mul _ _ (Real.exp_pos _).le (div_nonneg hC.le ht.le)
  · apply (le_div_iff₀ ht).mpr
    convert hp using 1 <;> ring
  · apply Real.exp_le_exp.mpr
    simpa [Complex.mul_re] using mul_le_mul_of_nonneg_right hmem.2 hy

end FujiiPaper
