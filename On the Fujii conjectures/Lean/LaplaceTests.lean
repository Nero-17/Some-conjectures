import RaceLaplace

open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace FujiiPaper
noncomputable section

/-- Every positive increment preserves complete monotonicity under the
difference f(x)-f(x+h). -/
theorem completelyMonotone_difference {f : ℝ → ℝ} (hf : CompletelyMonotone f)
    {h : ℝ} (hh : 0 ≤ h) : CompletelyMonotone (fun x => f x - f (x+h)) := by
  have hshift : ContDiffOn ℝ ∞ (fun x => f (x+h)) (Ioi 0) :=
    hf.1.comp (contDiffOn_id.add contDiffOn_const) (fun x hx => show 0 < x+h from add_pos_of_pos_of_nonneg hx hh)
  refine ⟨hf.1.sub hshift,?_⟩
  intro n x hx
  have smooth (j : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv j f) (Ioi 0) := by
    induction j with
    | zero => simpa using hf.1
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen isOpen_Ioi (by simp)
  have hd (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (iteratedDeriv n f) t :=
    ((smooth n).contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)
  let g := fun t => (-1:ℝ)^n * iteratedDeriv n f t
  have hanti : AntitoneOn g (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact continuousOn_const.mul (smooth n).continuousOn
    · intro t ht
      exact ((hd t (interior_subset ht)).const_mul ((-1:ℝ)^n)).differentiableWithinAt
    · intro t ht
      have h := hf.2 (n+1) t (interior_subset ht)
      simp only [pow_succ,iteratedDeriv_succ] at h
      dsimp only [g]
      rw [deriv_const_mul _ (hd t (interior_subset ht))]
      linarith
  change 0 ≤ (-1:ℝ)^n * iteratedDeriv n (f - fun x => f (x+h)) x
  rw [iteratedDeriv_sub ((hf.1.contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le (show (n:WithTop ℕ∞) ≤ ∞ by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤)))
    ((hshift.contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le (show (n:WithTop ℕ∞) ≤ ∞ by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))),iteratedDeriv_comp_add_const,mul_sub]
  exact sub_nonneg.mpr (hanti hx (add_pos_of_pos_of_nonneg hx hh) (by linarith))

/-- Alternating finite differences of a signed Laplace transform test its
density against t ↦ exp(-zt)(1-exp(-ht))^n. -/
theorem laplace_density_difference_tests {D f : ℝ → ℝ}
    (hi : ∀ z > 0, IntegrableOn (fun t => Real.exp (-(z*t))*D t) (Ioi 0))
    (he : ∀ z > 0, f z = ∫ t in Ioi (0:ℝ), Real.exp (-(z*t))*D t)
    (hf : CompletelyMonotone f) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) {z : ℝ} (hz : 0 < z) :
    0 ≤ ∫ t in Ioi (0:ℝ), (1-Real.exp (-(h*t)))^n * (Real.exp (-(z*t))*D t) := by
  let F := fun (n : ℕ) (x : ℝ) => ∫ t in Ioi (0:ℝ),
    (1-Real.exp (-(h*t)))^n * (Real.exp (-(x*t))*D t)
  have hint (j : ℕ) (x : ℝ) (hx : 0 < x) : IntegrableOn (fun t =>
      (1-Real.exp (-(h*t)))^j * (Real.exp (-(x*t))*D t)) (Ioi 0) := by
    apply (hi x hx).norm.mono'
    · exact (show Continuous (fun t : ℝ => (1-Real.exp (-(h*t)))^j) by fun_prop).aestronglyMeasurable.mul (hi x hx).1
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have h₁ : Real.exp (-(h*t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh ht.le))
      rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr h₁) j)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (sub_nonneg.mpr h₁) (by linarith [Real.exp_pos (-(h*t))]))
  have hcm (j : ℕ) : CompletelyMonotone (F j) := by
    induction j with
    | zero => exact completelyMonotone_congr (fun x hx => by simpa [F] using (he x hx).symm) hf
    | succ j ih =>
      apply completelyMonotone_congr _ (completelyMonotone_difference ih hh)
      intro x hx
      dsimp only [F]
      rw [← integral_sub (hint j x hx) (hint j (x+h) (add_pos_of_pos_of_nonneg hx hh))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [pow_succ,add_mul,neg_add,Real.exp_add]
      ring
  simpa [F] using (hcm n).2 0 z hz

/-- If the higher-order race is completely monotone, every beta-polynomial
test of the explicit lower-order race density is nonnegative. -/
theorem race_laplace_necessary_tests (kernel : MellinFamily) {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q)
    (hcm : CompletelyMonotone (fun z => -race kernel a (q+1) (z^(-1/a))))
    {h z : ℝ} (hh : 0 ≤ h) (hz : 0 < z) (n : ℕ) :
    0 ≤ ∫ t in Ioi (0:ℝ), (1-Real.exp (-(h*t)))^n *
      (Real.exp (-(z*t)) * (a⁻¹ * -race kernel a q (t^(1/a)) / t)) := by
  apply laplace_density_difference_tests (f := fun x => -race kernel a (q+1) (x^(-1/a))) _ _ hcm hh n hz
  · intro x hx
    simpa only [mul_div_assoc] using race_laplace_density_integrable kernel ha hq hx
  · intro x hx
    simpa only [mul_div_assoc] using race_laplace_density kernel ha hq hx

/-- Choosing h=log(2)/u makes the nonnegative test peak uniquely at u. -/
theorem race_laplace_local_tests (kernel : MellinFamily) {a q u : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hu : 0 < u)
    (hcm : CompletelyMonotone (fun z => -race kernel a (q+1) (z^(-1/a)))) (n : ℕ) :
    let h := Real.log 2 / u
    0 ≤ ∫ t in Ioi (0:ℝ), (Real.exp (-(h*t))*(1-Real.exp (-(h*t))))^n *
      (Real.exp (-t) * (a⁻¹ * -race kernel a q (t^(1/a)) / t)) := by
  intro h
  have hh : 0 < h := div_pos (Real.log_pos (by norm_num)) hu
  have ht := race_laplace_necessary_tests kernel ha hq hcm hh.le
    (show 0 < 1+(n:ℝ)*h by positivity) n
  convert ht using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [mul_pow, ← Real.exp_nat_mul, show -((1+(n:ℝ)*h)*t) = -t + (n:ℝ)*-(h*t) by ring,Real.exp_add]
  ring

theorem local_test_peak_gap {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    let h := Real.log 2 / u
    let P := fun t : ℝ => Real.exp (-(h*t))*(1-Real.exp (-(h*t)))
    P u = 1/4 ∧ ∃ b : ℝ, b < 1/4 ∧ ∀ t : ℝ, δ ≤ |t-u| → P t ≤ b := by
  intro h P
  have hh : 0 < h := div_pos (Real.log_pos (by norm_num)) hu
  have he : Real.exp (-(h*u)) = 1/2 := by
    dsimp [h]
    rw [div_mul_cancel₀ _ hu.ne',Real.exp_neg,Real.exp_log (by norm_num)]
    ring
  have hd : StrictAnti (fun t : ℝ => Real.exp (-(h*t))) := fun x y hxy =>
    Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hxy hh))
  let d := min (Real.exp (-(h*(u-δ)))-1/2) (1/2-Real.exp (-(h*(u+δ))))
  have h₁ := hd (show u-δ < u by linarith)
  have h₂ := hd (show u < u+δ by linarith)
  dsimp only at h₁ h₂
  rw [he] at h₁ h₂
  have hp : 0 < d := lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  refine ⟨by dsimp [P]; rw [he]; norm_num,1/4-d^2,by nlinarith [sq_pos_of_pos hp],?_⟩
  intro t ht
  have hdist : d ≤ |Real.exp (-(h*t))-1/2| := by
    rcases le_abs.mp ht with hl|hr
    · have ht' := hd.antitone (show u+δ ≤ t by linarith)
      exact (min_le_right _ _).trans (le_trans (by linarith :
        1/2-Real.exp (-(h*(u+δ))) ≤ -(Real.exp (-(h*t))-1/2)) (neg_le_abs _))
    · have ht' := hd.antitone (show t ≤ u-δ by linarith)
      exact (min_le_left _ _).trans (le_trans (sub_le_sub_right ht' _) (le_abs_self _))
  have hs := (sq_le_sq₀ hp.le (abs_nonneg _)).mpr hdist
  rw [sq_abs] at hs
  dsimp only [P]
  nlinarith

end
end FujiiPaper
