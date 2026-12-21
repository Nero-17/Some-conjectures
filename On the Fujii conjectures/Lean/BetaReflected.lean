import DiskLogarithm

open Set Metric
open scoped ComplexConjugate
namespace FujiiPaper
noncomputable section

def reflectedFactor (c a : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  ((r:ℂ)^2-conj (a-c)*(z-c))/r

private theorem reflected_norm {c a z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z-c‖ = r) :
    ‖reflectedFactor c a r z‖ = ‖z-a‖ := by
  have he : (z-c)*conj (z-c) = (r:ℂ)^2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, Complex.ofReal_pow]
  have h : (r:ℂ)^2-conj (a-c)*(z-c) = (z-c)*conj (z-a) := by
    rw [← he, ← mul_comm (z-c) (conj (a-c)), ← mul_sub, ← map_sub]
    congr 2
    ring
  rw [reflectedFactor, h, norm_div, norm_mul, Complex.norm_conj, hz, Complex.norm_of_nonneg hr.le]
  field_simp

theorem beta_reflected_disk (c : ℂ) {r M : ℝ} (hr : 0 < r)
    (hM : ∀ z : ℂ, ‖z-c‖ = r → ‖dirichletBeta z‖ ≤ M) :
    ∃ (S : Finset ℂ) (g : ℂ → ℂ),
      (∀ a, a ∈ S ↔ ‖a-c‖ ≤ r ∧ dirichletBeta a = 0) ∧
      (∀ z, AnalyticAt ℂ g z) ∧ (∀ z ∈ ball c r, g z ≠ 0) ∧
      (∀ z ∈ ball c r, ‖g z‖ ≤ M) ∧ ‖dirichletBeta c‖ ≤ ‖g c‖ ∧
      ∀ z, (∏ a ∈ S, (z-a)^betaMultiplicity a)*g z =
        (∏ a ∈ S, (reflectedFactor c a r z)^betaMultiplicity a)*dirichletBeta z := by
  classical
  let hf := beta_zeros_finite_on_compact (isCompact_closedBall c r)
  let S := hf.toFinset
  have hS (a : ℂ) : a ∈ S ↔ ‖a-c‖ ≤ r ∧ dirichletBeta a = 0 := by
    simpa only [mem_closedBall, dist_eq_norm] using hf.mem_toFinset (a := a)
  obtain ⟨v,hv,he,hv₀⟩ := beta_factor_exact S
  let g := fun z => (∏ a ∈ S, (reflectedFactor c a r z)^betaMultiplicity a)*v z
  have hg (z : ℂ) : AnalyticAt ℂ g z := by
    apply AnalyticAt.mul _ (hv z)
    rw [show (fun w => ∏ a ∈ S, reflectedFactor c a r w ^ betaMultiplicity a) =
        ∏ a ∈ S, (reflectedFactor c a r)^betaMultiplicity a by ext w; simp [Finset.prod_apply]]
    apply Finset.analyticAt_prod
    intro a _
    apply AnalyticAt.pow
    unfold reflectedFactor
    fun_prop (disch := exact Complex.ofReal_ne_zero.mpr hr.ne')
  have hb (z : ℂ) (hz : ‖z-c‖ = r) : ‖g z‖ ≤ M := by
    have h := hM z hz
    rw [he z] at h
    simpa only [g, norm_mul, norm_prod, norm_pow, reflected_norm hr hz] using h
  refine ⟨S,g,hS,hg,?_,?_,?_,?_⟩
  · intro z hz
    have hvz : v z ≠ 0 := fun h => (hv₀ z |>.mp h).2 ((hS z).mpr
      ⟨(mem_ball_iff_norm.mp hz).le,(hv₀ z |>.mp h).1⟩)
    apply mul_ne_zero _ hvz
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    apply pow_ne_zero
    apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')
    apply sub_ne_zero.mpr
    intro hh
    have hh' := congrArg norm hh
    rw [norm_pow, Complex.norm_of_nonneg hr.le, norm_mul, Complex.norm_conj] at hh'
    nlinarith [mul_le_mul_of_nonneg_right ((hS a).mp ha).1 (norm_nonneg (z-c)),
      mul_pos hr (sub_pos.mpr (mem_ball_iff_norm.mp hz))]
  · intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c r) isBounded_ball
      (show Differentiable ℂ g from fun w => (hg w).differentiableAt).diffContOnCl _ (subset_closure hz)
    rw [frontier_ball _ hr.ne']
    exact fun w hw => hb w (mem_sphere_iff_norm.mp hw)
  · rw [he c]
    simp only [g, norm_mul, norm_prod, norm_pow]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro a ha
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_sub_rev, reflectedFactor]
    simpa [pow_two, Complex.ofReal_ne_zero.mpr hr.ne', Complex.norm_of_nonneg hr.le, abs_of_pos hr] using ((hS a).mp ha).1
  · intro z
    rw [he z]
    dsimp only [g]
    ring

/-- For the reflected zero-free factor, the interior logarithmic derivative
is bounded entirely in terms of the original beta function. -/
theorem beta_reflected_derivative (c : ℂ) {r t M : ℝ} (ht : 0 ≤ t) (htr : t < r)
    (hc : dirichletBeta c ≠ 0) (hM : ∀ z : ℂ, ‖z-c‖ = r → ‖dirichletBeta z‖ ≤ M) :
    ∃ (S : Finset ℂ) (g : ℂ → ℂ),
      (∀ a, a ∈ S ↔ ‖a-c‖ ≤ r ∧ dirichletBeta a = 0) ∧
      (∀ z, AnalyticAt ℂ g z) ∧ (∀ z ∈ ball c r, g z ≠ 0) ∧
      (∀ z, (∏ a ∈ S, (z-a)^betaMultiplicity a)*g z =
        (∏ a ∈ S, (reflectedFactor c a r z)^betaMultiplicity a)*dirichletBeta z) ∧
      ∀ z, dist z c ≤ t → ‖deriv g z / g z‖ ≤
        2*((r+t)/(r-t))*(Real.log (M+1)-Real.log ‖dirichletBeta c‖)/(r-t) := by
  obtain ⟨S,g,hS,hg,hn,hb,hc',he⟩ := beta_reflected_disk c (ht.trans_lt htr) hM
  refine ⟨S,g,hS,hg,hn,he,fun z hz => ?_⟩
  have h := zero_free_disk_interior_bound ht htr hz
    (fun w _ => (hg w).differentiableAt.differentiableWithinAt) hn
    (fun w hw => lt_of_le_of_lt (hb w hw) (lt_add_one M))
  apply h.trans
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr htr.le)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num)
    (div_nonneg (by linarith) (sub_nonneg.mpr htr.le)))
  exact sub_le_sub_left (Real.log_le_log (norm_pos_iff.mpr hc) hc') _

private theorem reflected_log_bound {c a z : ℂ} {r t : ℝ} (ht : 0 ≤ t) (htr : t < r)
    (ha : ‖a-c‖ ≤ r) (hz : ‖z-c‖ ≤ t) :
    reflectedFactor c a r z ≠ 0 ∧ ‖logDeriv (reflectedFactor c a r) z‖ ≤ 1/(r-t) := by
  have hr := ht.trans_lt htr
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  let v := (r:ℂ)^2-conj (a-c)*(z-c)
  have htri := norm_sub_norm_le ((r:ℂ)^2) (conj (a-c)*(z-c))
  rw [norm_pow, Complex.norm_of_nonneg hr.le, norm_mul, Complex.norm_conj] at htri
  have hv : r*(r-t) ≤ ‖v‖ := by
    dsimp [v]
    nlinarith only [htri,mul_le_mul ha hz (norm_nonneg _) hr.le]
  have hpos := (mul_pos hr (sub_pos.mpr htr)).trans_le hv
  have hv' := norm_pos_iff.mp hpos
  refine ⟨div_ne_zero hv' hr', ?_⟩
  have hd := ((hasDerivAt_const z ((r:ℂ)^2)).sub (((hasDerivAt_id z).sub_const c).const_mul
    (conj (a-c)))).div_const (r:ℂ)
  have he : logDeriv (reflectedFactor c a r) z = -conj (a-c)/v := by
    rw [logDeriv_apply]
    change deriv (fun w : ℂ => ((r:ℂ)^2-conj (a-c)*(id w-c))/r) z / (v/r) = _
    have hdv := hd.deriv
    simp only [Pi.sub_apply] at hdv
    rw [hdv]
    simp only [mul_one,zero_sub]
    field_simp
  rw [he,norm_div,norm_neg,Complex.norm_conj, div_le_div_iff₀ hpos (sub_pos.mpr htr)]
  simpa using (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr htr.le)).trans hv

/-- Quantitative local partial fractions on an interior disk, with true zero
multiplicities and constants in terms of the original beta function. -/
theorem beta_disk_partial_fractions (c : ℂ) {r t M : ℝ} (ht : 0 ≤ t) (htr : t < r)
    (hc : dirichletBeta c ≠ 0) (hM : ∀ z : ℂ, ‖z-c‖ = r → ‖dirichletBeta z‖ ≤ M) :
    ∃ S : Finset ℂ, (∀ a, a ∈ S ↔ ‖a-c‖ ≤ r ∧ dirichletBeta a = 0) ∧
      ∀ z, dist z c ≤ t → dirichletBeta z ≠ 0 →
      ‖logDeriv dirichletBeta z - ∑ a ∈ S, (betaMultiplicity a : ℂ)/(z-a)‖ ≤
        2*((r+t)/(r-t))*(Real.log (M+1)-Real.log ‖dirichletBeta c‖)/(r-t) +
        (∑ a ∈ S, (betaMultiplicity a : ℝ))/(r-t) := by
  classical
  obtain ⟨S,g,hS,hg,hn,he,hg'⟩ := beta_reflected_derivative c ht htr hc hM
  refine ⟨S,hS,fun z hz hβ => ?_⟩
  let p := fun a w : ℂ => w-a
  let q := fun a => reflectedFactor c a r
  have hp (a : ℂ) (ha : a ∈ S) : p a z ≠ 0 := sub_ne_zero.mpr
    (fun h => hβ (h ▸ ((hS a).mp ha).2))
  have hq a (ha : a ∈ S) := reflected_log_bound ht htr ((hS a).mp ha).1 (by simpa [dist_eq_norm] using hz)
  have hdq (a : ℂ) : DifferentiableAt ℂ (q a) z := by unfold q reflectedFactor; fun_prop
  have hdp (a : ℂ) : DifferentiableAt ℂ (p a) z := differentiableAt_id.sub_const a
  have hlog (v : ℂ → ℂ → ℂ) (hv : ∀ a ∈ S, v a z ≠ 0) (hd : ∀ a, DifferentiableAt ℂ (v a) z)
      (f : ℂ → ℂ) (hf : f z ≠ 0) (hdf : DifferentiableAt ℂ f z) :
      logDeriv (fun w => (∏ a ∈ S, v a w ^ betaMultiplicity a)*f w) z =
        (∑ a ∈ S, (betaMultiplicity a:ℂ)*logDeriv (v a) z) + logDeriv f z := by
    rw [logDeriv_mul (f := fun w => ∏ a ∈ S, v a w ^ betaMultiplicity a) (g := f) z
      (Finset.prod_ne_zero_iff.mpr (fun a ha => pow_ne_zero _ (hv a ha))) hf
      (by
        rw [show (fun w => ∏ a ∈ S, v a w ^ betaMultiplicity a) =
            ∏ a ∈ S, (v a)^betaMultiplicity a by ext w; simp [Finset.prod_apply]]
        exact DifferentiableAt.finset_prod (fun a _ => (hd a).pow _)) hdf, logDeriv_prod]
    · simp only [logDeriv_fun_pow (hd _)]
    · exact fun a ha => pow_ne_zero _ (hv a ha)
    · exact fun a _ => (hd a).pow _
  have h := congrArg (fun F : ℂ → ℂ => logDeriv F z) (funext he)
  change logDeriv (fun w => (∏ a ∈ S, p a w ^ betaMultiplicity a)*g w) z =
    logDeriv (fun w => (∏ a ∈ S, q a w ^ betaMultiplicity a)*dirichletBeta w) z at h
  rw [hlog p hp hdp g (hn z (mem_ball.mpr (hz.trans_lt htr))) (hg z).differentiableAt,
    hlog q (fun a ha => (hq a ha).1) hdq _ hβ (dirichletBeta_entire z).differentiableAt] at h
  have hl (a : ℂ) : logDeriv (p a) z = 1/(z-a) := by
    rw [logDeriv_apply, show deriv (p a) z = 1 from ((hasDerivAt_id z).sub_const a).deriv]
  simp only [hl,mul_one_div] at h
  rw [show logDeriv dirichletBeta z - _ = logDeriv g z -
    ∑ a ∈ S, (betaMultiplicity a:ℂ)*logDeriv (q a) z by linear_combination -h]
  apply (norm_sub_le _ _).trans
  apply add_le_add (hg' z hz)
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro a ha
  rw [norm_mul, Complex.norm_natCast, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hq a ha).2 (Nat.cast_nonneg _)

end
end FujiiPaper
