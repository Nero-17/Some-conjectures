import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ContDiff
namespace FujiiPaper
noncomputable section

/-- The positive-measure direction of the Laplace criterion on the entire
open positive axis. No finiteness of the untilted measure is required. -/
theorem laplace_derivatives {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (t : Ω → ℝ) (ht : ∀ᵐ w ∂μ, 0 ≤ t w)
    (hconv : ∀ x : ℝ, 0 < x → Integrable (fun w => Real.exp (x * -t w)) μ) :
    ContDiffOn ℝ ∞ (mgf (fun w => -t w) μ) (Ioi 0) ∧
    ∀ j : ℕ, ∀ x : ℝ, 0 < x →
      0 ≤ (-1 : ℝ)^j * iteratedDeriv j (mgf (fun w => -t w) μ) x := by
  have interior_mem {x : ℝ} (hx : 0 < x) :
      x ∈ interior (integrableExpSet (fun w => -t w) μ) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Ioi_mem_nhds hx) (fun u hu => hconv u hu))
  constructor
  · exact fun x hx => (analyticAt_mgf (interior_mem hx)).contDiffAt.contDiffWithinAt
  · intro j x hx
    rw [iteratedDeriv_mgf (interior_mem hx), ← integral_const_mul]
    apply integral_nonneg_of_ae
    filter_upwards [ht] with w hw
    calc
      0 ≤ (t w)^j * Real.exp (x * -t w) := by positivity
      _ = _ := by
        rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]

private def primesIn (r : ℕ) : Set ℕ := {p | p.Prime ∧ p % 4 = r}

private def classMgf (r : ℕ) : ℝ → ℝ :=
  mgf (fun p : primesIn r => -(p.val : ℝ)) Measure.count

private theorem class_interior (r : ℕ) {x : ℝ} (hx : 0 < x) :
    x ∈ interior (integrableExpSet (fun p : primesIn r => -(p.val : ℝ)) Measure.count) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Ioi_mem_nhds hx)
  intro u hu
  apply integrable_count_iff.mpr
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_neg, neg_mul] using
    (Real.summable_pow_mul_exp_neg_nat_mul 0 hu).subtype (primesIn r)

/-- The ordinary negative exponential prime race, in its two residue classes. -/
def firstOrder (x : ℝ) : ℝ := classMgf 3 x - classMgf 1 x

theorem firstOrder_series {x : ℝ} (hx : 0 < x) :
    firstOrder x =
      (∑' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, Real.exp (-(x*p.val))) -
      (∑' p : {p : ℕ // p.Prime ∧ p % 4 = 1}, Real.exp (-(x*p.val))) := by
  have series (r : ℕ) : classMgf r x = ∑' p : primesIn r, Real.exp (-(x*p.val)) := by
    unfold classMgf mgf
    have hi : x ∈ integrableExpSet (fun p : primesIn r => -(p.val : ℝ)) Measure.count :=
      interior_subset (class_interior r hx)
    rw [integral_countable' hi]
    simp [mul_neg]
  exact congrArg₂ (· - ·) (series 3) (series 1)

private def weight (n : ℕ) : ℝ := (n : ℝ)^20 / 64^n

private theorem exp_at_log (n : ℕ) :
    Real.exp (Real.log 64 * -(n : ℝ)) = (64 ^ n : ℝ)⁻¹ := by
  rw [mul_neg, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]

private theorem weight_sum : Summable weight := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul 20 (Real.log_pos (by norm_num : (1 : ℝ) < 64))
  simpa [weight, neg_mul, ← mul_neg, exp_at_log, div_eq_mul_inv] using h

private theorem class_deriv (r : ℕ) :
    iteratedDeriv 20 (classMgf r) (Real.log 64) = ∑' p : primesIn r, weight p.val := by
  have h := class_interior r (Real.log_pos (by norm_num : (1 : ℝ) < 64))
  unfold classMgf
  rw [iteratedDeriv_mgf h, integral_countable' (integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 20)]
  simp only [count_real_singleton, one_smul, exp_at_log, weight, div_eq_mul_inv]
  congr 1
  funext p
  ring

private theorem weight_step (n : ℕ) (hn : 7 ≤ n) : weight (n+1) ≤ weight n * (1/2) := by
  have h : (n : ℝ) + 1 ≤ (8/7) * n := by
    have : (7 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) + 1) h 20
  rw [mul_pow] at hp
  have hp' : ((n : ℝ)+1)^20 ≤ 32 * (n : ℝ)^20 :=
    hp.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  unfold weight
  push_cast
  rw [pow_succ (64 : ℝ)]
  calc
    _ ≤ 32 * (n : ℝ)^20 / (64^n * 64) := div_le_div_of_nonneg_right hp' (by positivity)
    _ = _ := by field_simp; ring

private theorem tail_bound : (∑' j : ℕ, weight (j+7)) ≤ 2 * weight 7 := by
  have h (j : ℕ) : weight (j+7) ≤ weight 7 * (1/2)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      exact (weight_step (j+7) (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have geo := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have bound := ((summable_nat_add_iff 7).mpr weight_sum).tsum_le_tsum h (geo.mul_left (weight 7)).summable
  rw [(geo.mul_left (weight 7)).tsum_eq] at bound
  convert bound using 1
  ring

/-- An explicit derivative witness for the order-one exception in Theorem 2.3.
The term at 5 dominates the term at 3 and even the entire integer tail from 7. -/
theorem firstOrder_derivative_negative : iteratedDeriv 20 firstOrder (Real.log 64) < 0 := by
  have hx : 0 < Real.log 64 := Real.log_pos (by norm_num)
  change iteratedDeriv 20 (classMgf 3 - classMgf 1) (Real.log 64) < 0
  have smooth (r : ℕ) : ContDiffAt ℝ 20 (classMgf r) (Real.log 64) :=
    (analyticAt_mgf (class_interior r hx)).contDiffAt
  rw [iteratedDeriv_sub (smooth 3) (smooth 1), class_deriv, class_deriv, sub_neg]
  have hw (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity
  have h5 : weight 5 ≤ ∑' p : primesIn 1, weight p.val :=
    (weight_sum.subtype (primesIn 1)).le_tsum ⟨5, by change Nat.Prime 5 ∧ 5 % 4 = 1; decide⟩
      (fun p _ => hw p.val)
  apply lt_of_lt_of_le _ h5
  rw [tsum_subtype (primesIn 3) weight]
  have hs := weight_sum.indicator (primesIn 3)
  rw [← hs.sum_add_tsum_nat_add 7]
  have hstart : ∑ i ∈ Finset.range 7, (primesIn 3).indicator weight i = weight 3 := by
    norm_num [Finset.sum_range_succ, primesIn, Set.indicator, Nat.prime_three]
  rw [hstart]
  have htail := ((summable_nat_add_iff 7).mpr hs).tsum_le_tsum
    (fun j => Set.indicator_le_self' (fun n _ => hw n) (j+7))
    ((summable_nat_add_iff 7).mpr weight_sum)
  apply lt_of_le_of_lt (add_le_add_right (htail.trans tail_bound) _)
  norm_num [weight]

/-- Transfer the witness to any function identified with the prime series
on the positive axis. Values at zero and on the negative axis are immaterial. -/
theorem firstOrder_not_all_alternating {f : ℝ → ℝ}
    (h : EqOn f firstOrder (Ioi 0)) :
    ¬ (∀ j : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ)^j * iteratedDeriv j f x) := by
  intro hall
  have hx : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have heq : f =ᶠ[𝓝 (Real.log 64)] firstOrder := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using h hy
  have hneg := firstOrder_derivative_negative
  rw [← heq.iteratedDeriv_eq 20] at hneg
  have hpos := hall 20 _ hx
  norm_num at hpos
  linarith

end
end FujiiPaper
