import PeakDetection

open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace FujiiPaper
noncomputable section

/-- Iterated differences with positive, independently chosen increments. -/
def alternatingStep : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | h :: L, f => alternatingStep L (fun x => f x - f (x+h))

theorem completelyMonotone_steps {f : ℝ → ℝ} (hf : CompletelyMonotone f) (L : List ℝ)
    (hL : ∀ h ∈ L, 0 ≤ h) {x : ℝ} (hx : 0 < x) : 0 ≤ alternatingStep L f x := by
  induction L generalizing f with
  | nil => simpa [alternatingStep] using hf.2 0 x hx
  | cons h L ih =>
    exact ih (completelyMonotone_difference hf (hL h (by simp))) (fun t ht => hL t (by simp [ht]))

/-- For a smooth function positivity of all finite differences recovers
the alternating signs of all ordinary derivatives. -/
theorem completelyMonotone_of_steps {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (h : ∀ L : List ℝ, (∀ b ∈ L, 0 ≤ b) → ∀ x > 0, 0 ≤ alternatingStep L f x) :
    CompletelyMonotone f := by
  refine ⟨hf,?_⟩
  intro n
  induction n generalizing f with
  | zero => simpa [alternatingStep] using h [] (by simp)
  | succ n ih =>
    let g := fun x => (-1:ℝ)^n * iteratedDeriv n f x
    have hanti : AntitoneOn g (Ioi 0) := by
      intro x hx y hy hxy
      let b := y-x
      have hb : 0 ≤ b := sub_nonneg.mpr hxy
      have hshift : ContDiffOn ℝ ∞ (fun x => f (x+b)) (Ioi 0) :=
        hf.comp (contDiffOn_id.add contDiffOn_const) (fun x hx => show 0 < x+b from add_pos_of_pos_of_nonneg hx hb)
      have H := ih (hf.sub hshift) (fun L hL z hz => h (b::L) (by
        intro w hw; rcases List.mem_cons.mp hw with he|he
        · simpa [he] using hb
        · exact hL _ he) z hz) x hx
      change 0 ≤ (-1:ℝ)^n * iteratedDeriv n (f - fun x => f (x+b)) x at H
      rw [iteratedDeriv_sub ((hf.contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le (show (n:WithTop ℕ∞) ≤ ∞ by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤)))
        ((hshift.contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le (show (n:WithTop ℕ∞) ≤ ∞ by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))),
        iteratedDeriv_comp_add_const] at H
      dsimp only at H
      rw [show x+b = y by dsimp [b]; ring,mul_sub] at H
      exact sub_nonneg.mp H
    intro x hx
    have hD := hanti.derivWithin_nonpos (x := x) (s := Ioi 0)
    have smooth (j : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv j f) (Ioi 0) := by
      induction j with
      | zero => simpa using hf
      | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen isOpen_Ioi (by simp)
    have hd := ((smooth n).contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)
    rw [derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx)] at hD
    dsimp only [g] at hD
    rw [deriv_const_mul _ hd] at hD
    rw [iteratedDeriv_succ,pow_succ]
    linarith

private theorem scaled_steps_nonnegative {f : ℝ → ℝ} (hf : CompletelyMonotone f)
    {k : ℝ} (hk : 0 < k) (L : List ℝ) (hL : ∀ b ∈ L, 0 ≤ b) {x : ℝ} (hx : 0 < x) :
    0 ≤ alternatingStep L (fun z => f (z*k)) x := by
  induction L generalizing f with
  | nil => simpa [alternatingStep] using hf.2 0 (x*k) (mul_pos hx hk)
  | cons b L ih =>
    have H := ih (completelyMonotone_difference hf (mul_nonneg (hL b (by simp)) hk.le))
      (fun t ht => hL t (by simp [ht]))
    simpa only [alternatingStep,add_mul] using H

private theorem averaged_steps_nonnegative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ → ℝ} {g : ℝ → ℝ}
    (hi : ∀ x > 0, Integrable (fun w => F w x) μ)
    (he : ∀ x > 0, g x = ∫ w, F w x ∂μ)
    (hp : ∀ᵐ w ∂μ, ∀ L : List ℝ, (∀ b ∈ L, 0 ≤ b) → ∀ x > 0, 0 ≤ alternatingStep L (F w) x)
    (L : List ℝ) (hL : ∀ b ∈ L, 0 ≤ b) {x : ℝ} (hx : 0 < x) : 0 ≤ alternatingStep L g x := by
  induction L generalizing F g with
  | nil =>
    rw [alternatingStep,he x hx]
    exact integral_nonneg_of_ae (hp.mono fun w hw => hw [] (by simp) x hx)
  | cons b L ih =>
    have hb := hL b (by simp)
    apply ih (F := fun w z => F w z - F w (z+b))
    · exact fun z hz => (hi z hz).sub (hi _ (add_pos_of_pos_of_nonneg hz hb))
    · intro z hz
      rw [integral_sub (hi z hz) (hi _ (add_pos_of_pos_of_nonneg hz hb)),← he z hz,← he _ (add_pos_of_pos_of_nonneg hz hb)]
    · filter_upwards [hp] with w hw
      intro T hT z hz
      exact hw (b::T) (fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ hb) (hT t)) z hz
    · exact fun t ht => hL t (by simp [ht])

private theorem alternatingStep_const_mul (L : List ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    alternatingStep L (fun z => c*f z) x = c*alternatingStep L f x := by
  induction L generalizing f with
  | nil => rfl
  | cons h L ih => simpa only [alternatingStep,mul_sub] using ih (fun z => f z-f (z+h))

/-- A subunit completely monotone race would pass all its difference signs
through positive convolution to the smooth, obstructed order-one race. -/
theorem subunit_order_obstruction (kernel : MellinFamily) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hr₁ : r < 1) :
    ¬ CompletelyMonotone (fun z => -race kernel a r (z^(-1/a))) := by
  intro hf
  apply order_one_obstruction_of_moments kernel ha
  apply completelyMonotone_of_steps (first_order_transform_smooth kernel ha (first_order_kernel_eq kernel ha))
  let F := fun v z : ℝ => -(kernel.K a (1-r) v * race kernel a r (z^(-1/a)*v) / v)
  have hmean (z : ℝ) (hz : 0 < z) := race_fractional_convolution_integrable_eq kernel ha hr (sub_pos.mpr hr₁)
    (Real.rpow_pos_of_pos hz (-1/a))
  intro T hT y hy
  refine averaged_steps_nonnegative (μ := volume.restrict (Ioi 0)) (F := F) ?_ ?_ ?_ T hT hy
  · exact fun z hz => (hmean z hz).1.neg
  · intro z hz
    change _ = ∫ v in Ioi (0:ℝ), -_
    rw [integral_neg,← (hmean z hz).2]
    simp
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    intro L hL x hx
    have hv' : 0 < v := hv
    let k := v^(-a)
    have hk : 0 < k := Real.rpow_pos_of_pos hv' _
    have hscale (z : ℝ) (hz : 0 < z) : (z*k)^(-1/a) = z^(-1/a)*v := by
      rw [Real.mul_rpow hz.le hk.le,show k = v^(-a) from rfl,← Real.rpow_mul hv'.le]
      rw [show -a*(-1/a) = 1 by field_simp,Real.rpow_one]
    have hcongr (T : List ℝ) {f g : ℝ → ℝ} (H : EqOn f g (Ioi 0))
        (hT : ∀ b ∈ T, 0 ≤ b) : EqOn (alternatingStep T f) (alternatingStep T g) (Ioi 0) := by
      induction T generalizing f g with
      | nil => exact H
      | cons b T ih =>
        apply ih
        · intro y hy
          exact congrArg₂ (·-·) (H hy) (H (add_pos_of_pos_of_nonneg hy (hT b (by simp))))
        · exact fun t ht => hT t (by simp [ht])
    let f := fun z : ℝ => -race kernel a r (z^(-1/a))
    have e : EqOn (F v) (fun z => (kernel.K a (1-r) v / v)*f (z*k)) (Ioi 0) := by
      intro z hz
      dsimp only [F,f]
      rw [hscale _ hz]
      ring
    rw [hcongr L e hL hx,alternatingStep_const_mul]
    exact mul_nonneg (div_nonneg (kernel.positive _ _ _ ha (sub_pos.mpr hr₁) hv').le hv'.le)
      (scaled_steps_nonnegative hf hk L hL hx)

theorem completelyMonotone_iff_globalOrder (kernel : MellinFamily) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hg : 0 < globalOrder kernel a)
    (hex : ∃ s : ℝ, 0 < s ∧ ∀ X > 0, race kernel a s X ≤ 0) :
    CompletelyMonotone (fun z => -race kernel a r (z^(-1/a))) ↔ 1+globalOrder kernel a ≤ r := by
  rcases lt_trichotomy r 1 with h|h|h
  · exact iff_of_false (subunit_order_obstruction kernel ha hr h) (by linarith)
  · subst r
    exact iff_of_false (order_one_obstruction_of_moments kernel ha) (by linarith)
  · exact completelyMonotone_iff_globalOrder_of_one_lt kernel ha h hex

theorem laplaceCriterion_of_admissible_order (kernel : MellinFamily) (hRH : BetaCriticalLine)
    (ρ : CriticalBetaZero) (hex : ∀ a > 0, ∃ s : ℝ, 0 < s ∧ ∀ X > 0, race kernel a s X ≤ 0) :
    LaplaceCriterion kernel := by
  intro a r ha hr
  exact completelyMonotone_iff_globalOrder kernel ha hr ((criticalOrder_pos_of_zero kernel hRH ha ρ).trans_le
    (criticalOrder_le_globalOrder kernel hRH ha (hex a ha))) (hex a ha)

end
end FujiiPaper
