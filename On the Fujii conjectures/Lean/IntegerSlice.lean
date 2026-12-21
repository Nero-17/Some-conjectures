import Paper
import Convolution
import Laplace

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal
namespace FujiiPaper
noncomputable section

/-- The exponential slice identity turns the explicit derivative computation
into the failure of complete monotonicity for the actual first-order race. -/
theorem first_race_not_completelyMonotone (kernel : MellinFamily)
    (hexp : ∀ t > 0, kernel.K 1 1 t = Real.exp (-t)) :
    ¬ CompletelyMonotone (fun x => -race kernel 1 1 (1/x)) := by
  intro h
  apply firstOrder_not_all_alternating (f := fun x => -race kernel 1 1 (1/x)) _ h.2
  intro x hx
  rw [firstOrder_series hx]
  have heq (r : ℕ) :
      (∑' p : {p : ℕ // p.Prime ∧ p % 4 = r}, kernel.K 1 1 ((p.val : ℝ)/(1/x))) =
        ∑' p : {p : ℕ // p.Prime ∧ p % 4 = r}, Real.exp (-(x*p.val)) := by
    apply tsum_congr
    intro p
    have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.1.pos
    have hx' : 0 < x := hx
    rw [hexp _ (by positivity)]
    simp [div_eq_mul_inv, mul_comm]
  simp only [race, heq, neg_sub]

/-- A smoothed positive density yields complete monotonicity in the
reciprocal variable. Absolute convergence at X=1 supplies measurability. -/
theorem laplaceStep_completelyMonotone {F : ℝ → ℝ}
    (hpos : ∀ t, 0 < t → 0 ≤ F t)
    (hint : ∀ X : ℝ, 0 < X →
      IntegrableOn (fun t => Real.exp (-(t/X)) * F t / t) (Ioi 0)) :
    CompletelyMonotone (fun x => laplaceStep F (1/x)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let density : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (F t / t)
  have hd : AEMeasurable (fun t => F t / t) μ := by
    convert Real.measurable_exp.aemeasurable.mul (hint 1 zero_lt_one).aemeasurable using 1
    funext t
    simp [Real.exp_neg, ← mul_div_assoc, ← mul_assoc, (Real.exp_pos t).ne']
  have hm : AEMeasurable density μ := hd.ennreal_ofReal
  have hfinite : ∀ᵐ t ∂μ, density t < ⊤ := .of_forall (fun _ => ENNReal.ofReal_lt_top)
  have integrand (x : ℝ) :
      (fun t => (density t).toReal • Real.exp (x * -(max t 0))) =ᵐ[μ]
      (fun t => Real.exp (-(t/(1/x))) * F t / t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    simp only [density, ENNReal.toReal_ofReal (div_nonneg (hpos t ht') ht'.le),
      smul_eq_mul, max_eq_left ht'.le, one_div, div_inv_eq_mul, mul_neg, mul_comm x t]
    ring
  have conv (x : ℝ) (hx : 0 < x) :
      Integrable (fun t : ℝ => Real.exp (x * -(max t 0))) (μ.withDensity density) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hm hfinite]
    exact (hint _ (one_div_pos.mpr hx)).congr (integrand x).symm
  have eq : (fun x => laplaceStep F (1/x)) = mgf (fun t : ℝ => -(max t 0)) (μ.withDensity density) := by
    funext x
    unfold laplaceStep mgf
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm hfinite]
    exact integral_congr_ae (integrand x).symm
  rw [eq]
  exact laplace_derivatives (μ.withDensity density) (fun t : ℝ => max t 0)
    (.of_forall fun t => le_max_right t 0) conv

theorem completelyMonotone_congr {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0))
    (hg : CompletelyMonotone g) : CompletelyMonotone f := by
  refine ⟨hg.1.congr h, ?_⟩
  intro j x hx
  have heq : f =ᶠ[𝓝 x] g := by filter_upwards [Ioi_mem_nhds hx] with y hy using h hy
  rw [heq.iteratedDeriv_eq j]
  exact hg.2 j x hx

/-- Assembly of Theorem 2.3. Its remaining analytic inputs are the
first-order sign and divergence, kernel identification at (1,1), and the
absolute convergence and Fubini identity for the prime sums. -/
theorem integerSlice_of_convolution (kernel : MellinFamily)
    (hexp : ∀ t > 0, kernel.K 1 1 t = Real.exp (-t))
    (hbase : (∀ X, 0 < X → race kernel 1 1 X < 0) ∧ Tendsto (race kernel 1 1) atTop atBot)
    (hint : ∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, 0 < X →
      IntegrableOn (fun t => Real.exp (-(t/X)) * (-race kernel 1 k t) / t) (Ioi 0))
    (hrec : ∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, 0 < X →
      -race kernel 1 (k+1 : ℕ) X = laplaceStep (fun t => -race kernel 1 k t) X) :
    IntegerSlice kernel := by
  have hall := integer_signs_of_recurrence (fun (k : ℕ) X => -race kernel 1 k X)
    ⟨fun X hX => by simpa using hbase.1 X hX, by simpa using tendsto_neg_atTop_iff.mpr hbase.2⟩
    hrec hint
  intro k hk
  obtain ⟨hs, hd⟩ := hall k hk
  refine ⟨fun X hX => by simpa using hs X hX, tendsto_neg_atTop_iff.mp hd, ?_⟩
  constructor
  · intro hcm
    by_contra h
    have : k = 1 := by omega
    subst k
    exact first_race_not_completelyMonotone kernel hexp (by simpa using hcm)
  · intro hk2
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hj : 1 ≤ j := by omega
    apply completelyMonotone_congr (g := fun x => laplaceStep (fun t => -race kernel 1 j t) (1/x))
    · exact fun x hx => hrec j hj _ (one_div_pos.mpr hx)
    · exact laplaceStep_completelyMonotone (fun t ht => ((hall j hj).1 t ht).le) (hint j hj)

end
end FujiiPaper
