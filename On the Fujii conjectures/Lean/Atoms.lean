import IntegerSlice
import Mathlib.Analysis.Normed.Group.Tannery

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ContDiff
namespace FujiiPaper
noncomputable section

private abbrev primeClass (r : ℕ) := {p : ℕ // p.Prime ∧ p % 4 = r}

theorem summable_exp_neg_mul_nat_rpow {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Summable (fun n : ℕ => Real.exp (-(x * (n : ℝ)^a))) := by
  apply Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => 1 / (n : ℝ)^2)
    (Real.summable_one_div_nat_pow.mpr (by decide))
  have bound := (isLittleO_log_rpow_atTop ha).bound (show 0 < x/2 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually bound, eventually_ge_atTop 1] with n hn hn1
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hn'
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn'),
    abs_of_pos (Real.rpow_pos_of_pos hn0 a)] at hn
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-(2 * Real.log n)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn0]; ring

private def classTransform (r : ℕ) (a : ℝ) : ℝ → ℝ :=
  mgf (fun p : primeClass r => -((p.val : ℝ)^a)) Measure.count

/-- An exponential prime sum in a single residue class converges at every
positive scale, for every positive exponent. -/
theorem exponential_class_summable (r : ℕ) {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    Summable (fun p : {p : ℕ // p.Prime ∧ p % 4 = r} =>
      Real.exp (-(((p.val : ℝ)/X)^a))) := by
  have hs := (summable_exp_neg_mul_nat_rpow ha (inv_pos.mpr (Real.rpow_pos_of_pos hX a))).subtype
    {p : ℕ | p.Prime ∧ p % 4 = r}
  apply hs.congr
  intro p
  dsimp only [Function.comp_apply]
  rw [Real.div_rpow (Nat.cast_nonneg _) hX.le, div_eq_inv_mul]

private theorem interior_power (r : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x ∈ interior (integrableExpSet (fun p : primeClass r => -((p.val : ℝ)^a)) Measure.count) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Ioi_mem_nhds hx)
  intro u hu
  apply integrable_count_iff.mpr
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_neg] using
    (summable_exp_neg_mul_nat_rpow ha hu).subtype {p : ℕ | p.Prime ∧ p % 4 = r}

private def peak (s t : ℝ) := t/s * Real.exp (1-t/s)

private theorem peak_le (s t : ℝ) : peak s t ≤ 1 := by
  rw [peak, show 1-t/s = -(t/s-1) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (t/s-1)]

private theorem peak_lt {s t : ℝ} (hs : 0 < s) (hne : t ≠ s) : peak s t < 1 := by
  have h : t/s-1 ≠ 0 := by
    intro e
    exact hne (by have := (div_eq_iff hs.ne').mp (sub_eq_zero.mp e); linarith)
  rw [peak, show 1-t/s = -(t/s-1) by ring, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  linarith [Real.add_one_lt_exp h]

private theorem normalize (s t : ℝ) (n : ℕ) :
    (Real.exp 1 / s)^n * ((-1:ℝ)^n * ((-t)^n * Real.exp (((n:ℝ)/s + 1)*(-t)))) =
      peak s t ^ n * Real.exp (-t) := by
  rw [← mul_assoc ((-1:ℝ)^n), ← mul_pow, neg_one_mul, neg_neg]
  simp only [peak, div_pow, mul_pow, ← Real.exp_nat_mul]
  rw [show (Real.exp ((n:ℝ)*1)/s^n)*(t^n*Real.exp (((n:ℝ)/s+1)*(-t))) =
    (t^n/s^n)*(Real.exp ((n:ℝ)*1)*Real.exp (((n:ℝ)/s+1)*(-t))) by ring]
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem normalized_deriv (r : ℕ) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (n : ℕ) :
    (Real.exp 1 / s)^n * ((-1:ℝ)^n * iteratedDeriv n (classTransform r a) ((n:ℝ)/s+1)) =
      ∑' p : primeClass r, peak s ((p.val : ℝ)^a)^n * Real.exp (-((p.val : ℝ)^a)) := by
  have hx : 0 < (n:ℝ)/s+1 := by positivity
  have hi := interior_power r ha hx
  unfold classTransform
  rw [iteratedDeriv_mgf hi, integral_countable' (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hi n)]
  simp only [count_real_singleton, one_smul, ← tsum_mul_left]
  exact tsum_congr (fun p => normalize s ((p.val : ℝ)^a) n)

/-- A negative atom at 5^a prevents complete monotonicity of the exponential
slice for every a>0. Concentrating the normalized derivatives at this atom
uses no assumptions about zeros of any L-function. -/
theorem exponential_atom_obstruction {a : ℝ} (ha : 0 < a) :
    ¬ CompletelyMonotone (classTransform 3 a - classTransform 1 a) := by
  intro hcm
  let s := (5:ℝ)^a
  have hs : 0 < s := Real.rpow_pos_of_pos (by norm_num) a
  let term (n : ℕ) (t : ℝ) := peak s t ^ n * Real.exp (-t)
  have nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ peak s t := mul_nonneg (div_nonneg ht hs.le) (Real.exp_pos _).le
  have dom {r n : ℕ} (p : primeClass r) : ‖term n ((p.val : ℝ)^a)‖ ≤ Real.exp (-((p.val : ℝ)^a)) := by
    have h := nonneg (Real.rpow_nonneg (Nat.cast_nonneg p.val) a)
    unfold term
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg h _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ h (peak_le _ _))
  have summ (r : ℕ) : Summable (fun p : primeClass r => Real.exp (-((p.val : ℝ)^a))) := by
    simpa using (summable_exp_neg_mul_nat_rpow ha zero_lt_one).subtype {p : ℕ | p.Prime ∧ p % 4 = r}
  have lim : Tendsto (fun n => ∑' p : primeClass 3, term n ((p.val : ℝ)^a)) atTop (𝓝 0) := by
    have hpoint (p : primeClass 3) : Tendsto (fun n => term n ((p.val : ℝ)^a)) atTop (𝓝 0) := by
      have hne : (p.val : ℝ)^a ≠ s := by
        intro e
        have ep := (Real.rpow_left_inj (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 5) ha.ne').mp e
        have : p.val = 5 := by exact_mod_cast ep
        have hc := p.property.2
        omega
      simpa [term] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) a)) (peak_lt hs hne)).mul_const
        (Real.exp (-((p.val : ℝ)^a)))
    simpa using tendsto_tsum_of_dominated_convergence (summ 3) hpoint
      (Filter.Eventually.of_forall fun n p => dom (n := n) p)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (Real.exp_pos (-s))).exists
  have hx : 0 < (n:ℝ)/s+1 := by positivity
  have smooth (r : ℕ) : ContDiffAt ℝ n (classTransform r a) ((n:ℝ)/s+1) :=
    (analyticAt_mgf (interior_power r ha hx)).contDiffAt
  have hdiff := hcm.2 n _ hx
  rw [iteratedDeriv_sub (smooth 3) (smooth 1), mul_sub, sub_nonneg] at hdiff
  have hnorm := mul_le_mul_of_nonneg_left hdiff (pow_nonneg (div_nonneg (Real.exp_pos 1).le hs.le) n)
  rw [normalized_deriv 1 ha hs, normalized_deriv 3 ha hs] at hnorm
  let five : primeClass 1 := ⟨5, by decide⟩
  have hsingle := ((summ 1).of_norm_bounded (fun p => dom (n := n) p)).le_tsum five
    (fun p _ => mul_nonneg (pow_nonneg (nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) a)) _)
      (Real.exp_pos _).le)
  have h5 : term n ((five.val : ℝ)^a) = Real.exp (-s) := by
    change peak s s ^ n * Real.exp (-s) = _
    simp [peak, hs.ne']
  exact (not_lt_of_ge ((h5 ▸ hsingle).trans hnorm)) hn

private theorem first_order_transform_eq (kernel : MellinFamily) {a : ℝ} (ha : 0 < a)
    (hexp : ∀ t > 0, kernel.K a 1 t = Real.exp (-(t^a))) :
    EqOn (classTransform 3 a - classTransform 1 a) (fun z => -race kernel a 1 (z^(-1/a))) (Ioi 0) := by
  intro z hz
  have hz' : 0 < z := hz
  have hc (r : ℕ) : classTransform r a z =
      ∑' p : primeClass r, kernel.K a 1 ((p.val : ℝ) / z ^ (-1/a)) := by
    unfold classTransform mgf
    have hi : z ∈ integrableExpSet (fun p : primeClass r => -((p.val : ℝ)^a)) Measure.count :=
      interior_subset (interior_power r ha hz')
    rw [integral_countable' hi]
    apply tsum_congr
    intro p
    have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.1.pos
    have hx := Real.rpow_pos_of_pos hz' (-1/a)
    rw [hexp _ (div_pos hp hx), Real.div_rpow hp.le hx.le, ← Real.rpow_mul hz'.le,
      show (-1/a)*a = -1 by field_simp]
    simp [Real.rpow_neg hz'.le, mul_comm]
  change classTransform 3 a z - classTransform 1 a z = _
  rw [hc 3, hc 1]
  simp only [race, neg_sub]

theorem first_order_transform_smooth (kernel : MellinFamily) {a : ℝ} (ha : 0 < a)
    (hexp : ∀ t > 0, kernel.K a 1 t = Real.exp (-(t^a))) :
    ContDiffOn ℝ ∞ (fun z => -race kernel a 1 (z^(-1/a))) (Ioi 0) := by
  have hs (r : ℕ) : ContDiffOn ℝ ∞ (classTransform r a) (Ioi 0) := fun x hx =>
    (analyticAt_mgf (interior_power r ha hx)).contDiffAt.contDiffWithinAt
  exact ((hs 3).sub (hs 1)).congr (first_order_transform_eq kernel ha hexp).symm

theorem order_one_obstruction (kernel : MellinFamily) {a : ℝ} (ha : 0 < a)
    (hexp : ∀ t > 0, kernel.K a 1 t = Real.exp (-(t^a))) :
    ¬ CompletelyMonotone (fun z => -race kernel a 1 (z ^ (-1/a))) := by
  intro hcm
  exact exponential_atom_obstruction ha (completelyMonotone_congr (first_order_transform_eq kernel ha hexp) hcm)

end
end FujiiPaper
