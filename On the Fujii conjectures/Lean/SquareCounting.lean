import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.AbelSummation
import RequestProject.PNT

open Filter Asymptotics MeasureTheory
open scoped Topology
namespace FujiiPaper

/-- The logarithmic integral with the same lower endpoint as the
prime-counting input used for partial summation. -/
noncomputable def primeLogIntegral (x : ℝ) : ℝ := ∫ t in (2:ℝ)..x, 1/Real.log t

/-- Convert the medium-strength prime number theorem to the exact
four-logarithm error needed for the square contribution. -/
theorem prime_counting_four_logs_of_medium_error
    (hπ : ∃ c : ℝ, 0 < c ∧
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - primeLogIntegral x)
        =O[atTop] (fun x : ℝ => x * Real.exp (-c * (Real.log x)^((1:ℝ)/10)))) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - primeLogIntegral x)
      =O[atTop] (fun x : ℝ => x/(Real.log x)^4) := by
  obtain ⟨c,hc,h⟩ := hπ
  apply h.trans
  apply isBigO_iff.mpr
  refine ⟨(40/c)^40,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx' := lt_trans zero_lt_one hx
  have hl := Real.log_pos hx
  let t := c*(Real.log x)^((1:ℝ)/10)
  have ht : 0 < t := by dsimp [t]; positivity
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ t/40)
    (show t/40 ≤ Real.exp (t/40) by linarith [Real.add_one_le_exp (t/40)]) 40
  have he : Real.exp (t/40)^40 = Real.exp t := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [he] at hpow
  have hp : ((Real.log x)^((1:ℝ)/10))^40 = (Real.log x)^4 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hl.le]
    norm_num <;> exact Real.rpow_natCast _ 4
  have hs : (c/40)^40*(Real.log x)^4 ≤ Real.exp t := by
    rw [← hp,← mul_pow]
    convert hpow using 2 <;> dsimp [t] <;> ring
  simp only [Real.norm_eq_abs,abs_of_pos (mul_pos hx' (Real.exp_pos _)),
    abs_of_pos (div_pos hx' (pow_pos hl 4))]
  change x * Real.exp (-c*(Real.log x)^((1:ℝ)/10)) ≤ _
  rw [show -c*(Real.log x)^((1:ℝ)/10) = -t by dsimp [t]; ring,Real.exp_neg]
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ (40/c)^40 by positivity)
  rw [← mul_assoc,← mul_pow,show 40/c*(c/40)=(1:ℝ) by field_simp,one_pow,one_mul] at hmul
  calc
    _ = x / Real.exp t := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      calc
        x = x*(Real.log x)^4/(Real.log x)^4 := by field_simp
        _ ≤ x*((40/c)^40*Real.exp t)/(Real.log x)^4 := by gcongr
        _ = _ := by ring

private theorem sum_prime_indicator (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, if k.Prime then (1:ℝ) else 0) = (Nat.primeCounting n : ℝ) := by
  have he : Finset.Icc 0 n = Finset.range (n+1) := by ext k; simp <;> omega
  rw [he]; simp only [Finset.sum_boole]
  exact_mod_cast Nat.primesBelow_card_eq_primeCounting' (n+1)

/-- Partial summation against the actual prime counting step function
on an interval with arbitrary real endpoints. -/
theorem prime_sum_abel {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hi : IntegrableOn (deriv f) (Set.Icc a b)) :
    (∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f k) =
      f b*(Nat.primeCounting ⌊b⌋₊ : ℝ) - f a*(Nat.primeCounting ⌊a⌋₊ : ℝ) -
        ∫ t in Set.Ioc a b, deriv f t*(Nat.primeCounting ⌊t⌋₊ : ℝ) := by
  let c := fun n : ℕ => if n.Prime then (1:ℝ) else 0
  have hc := sum_prime_indicator
  have h := sum_mul_eq_sub_sub_integral_mul c ha hab hd hi
  dsimp only [c] at h
  simp_rw [hc] at h
  simpa [c,Finset.sum_filter] using h

theorem primeLogIntegral_hasDerivAt {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt primeLogIntegral (1/Real.log x) x := by
  have hc (z : ℝ) (hz : 2 ≤ z) : ContinuousAt (fun t : ℝ => 1/Real.log t) z :=
    continuousAt_const.div (Real.continuousAt_log (by linarith)) (Real.log_pos (by linarith)).ne'
  apply intervalIntegral.integral_hasDerivAt_right
  · exact ContinuousOn.intervalIntegrable_of_Icc hx (fun z hz => (hc z hz.1).continuousWithinAt)
  · exact (show Measurable (fun t : ℝ => 1/Real.log t) by fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hc x hx

/-- The discrepancy of a weighted prime sum from its logarithmic density
is expressed entirely through the two boundary values and one variation integral. -/
theorem prime_sum_density_discrepancy {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hc : ContinuousOn (deriv f) (Set.Icc a b)) :
    let E := fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) - primeLogIntegral t
    (∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f k) -
      (∫ t in Set.Ioc a b, f t / Real.log t) =
      f b*E b - f a*E a - ∫ t in Set.Ioc a b, deriv f t*E t := by
  intro E
  have hi := hc.integrableOn_Icc (μ := volume)
  have hli : ContinuousOn primeLogIntegral (Set.Icc a b) :=
    fun t ht => (primeLogIntegral_hasDerivAt (ha.trans ht.1)).continuousAt.continuousWithinAt
  have hprod := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab (hc.mul hli)
  have hfc : ContinuousOn f (Set.Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hden : IntervalIntegrable (fun t => f t / Real.log t) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hfc.div
      (fun t ht => (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt)
      (fun t ht => (Real.log_pos (by linarith [ht.1])).ne'))
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => f t*primeLogIntegral t) (f' := fun t => deriv f t*primeLogIntegral t + f t/Real.log t)
    (a := a) (b := b) (fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      convert (hd t ht).hasDerivAt.mul (primeLogIntegral_hasDerivAt (ha.trans ht.1)) using 1 <;> ring)
    (hprod.add hden)
  change IntervalIntegrable (fun t => deriv f t * primeLogIntegral t) volume a b at hprod
  rw [intervalIntegral.integral_add hprod hden] at hft
  simp only [intervalIntegral.integral_of_le hab] at hft
  let c := fun n : ℕ => if n.Prime then (1:ℝ) else 0
  have hp := integrableOn_mul_sum_Icc c (m := 0) (by linarith : 0 ≤ a) hi
  dsimp only [c] at hp
  simp_rw [sum_prime_indicator] at hp
  rw [prime_sum_abel (by linarith) hab f hd hi]
  simp only [E,mul_sub]
  rw [integral_sub (hp.mono_set Set.Ioc_subset_Icc_self) hprod.1]
  linarith only [hft]

/-- The four-logarithm discrepancy for the actual prime counting function. -/
theorem prime_counting_four_logs :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - primeLogIntegral x)
      =O[atTop] (fun x : ℝ => x/(Real.log x)^4) :=
  prime_counting_four_logs_of_medium_error Erdos768.pnt_li_error

/-- A continuous majorant for the counting error on an interval controls the
weighted discrepancy through the endpoints and the total variation. -/
theorem prime_sum_discrepancy_weighted_variation {a b : ℝ} {D : ℝ → ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hc : ContinuousOn (deriv f) (Set.Icc a b))
    (hcont : ContinuousOn D (Set.Icc a b))
    (hD : ∀ t ∈ Set.Icc a b, |(Nat.primeCounting ⌊t⌋₊ : ℝ) - primeLogIntegral t| ≤ D t) :
    |(∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f k) -
      (∫ t in Set.Ioc a b, f t / Real.log t)| ≤
      |f a| * D a + |f b| * D b + ∫ t in Set.Ioc a b, |deriv f t| * D t := by
  let E := fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) - primeLogIntegral t
  have hbound (t : ℝ) (ht : t ∈ Set.Icc a b) : |f t * E t| ≤ |f t| * D t := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD t ht) (abs_nonneg _)
  have hmajor : IntegrableOn (fun t => |deriv f t| * D t) (Set.Ioc a b) :=
    (hc.abs.mul hcont).integrableOn_Icc (μ := volume) |>.mono_set Set.Ioc_subset_Icc_self
  have hli : ContinuousOn primeLogIntegral (Set.Ioc a b) :=
    fun t ht => (primeLogIntegral_hasDerivAt (ha.trans ht.1.le)).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable E (volume.restrict (Set.Ioc a b)) :=
    (show Measurable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) by fun_prop).aestronglyMeasurable.sub
      (hli.aestronglyMeasurable measurableSet_Ioc)
  have hpoint : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), ‖deriv f t * E t‖ ≤ |deriv f t| * D t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
  have hsmall := hmajor.mono' ((hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mul hmeas) hpoint
  have hI := (norm_integral_le_integral_norm (fun t => deriv f t * E t) (μ := volume.restrict (Set.Ioc a b))).trans (integral_mono_ae hsmall.norm hmajor hpoint)
  rw [Real.norm_eq_abs] at hI
  rw [prime_sum_density_discrepancy ha hab f hd hc]
  change |f b * E b - f a * E a - _| ≤ _
  have h₁ := abs_sub (f b * E b) (f a * E a)
  have h₂ := abs_sub (f b * E b - f a * E a) (∫ t in Set.Ioc a b, deriv f t * E t)
  linarith [hbound a ⟨le_rfl, hab⟩, hbound b ⟨hab, le_rfl⟩]

/-- A uniform bound for the counting error on an interval controls the
weighted discrepancy through the endpoints and the total variation. -/
theorem prime_sum_discrepancy_variation {a b D : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hc : ContinuousOn (deriv f) (Set.Icc a b))
    (hD : ∀ t ∈ Set.Icc a b, |(Nat.primeCounting ⌊t⌋₊ : ℝ) - primeLogIntegral t| ≤ D) :
    |(∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f k) -
      (∫ t in Set.Ioc a b, f t / Real.log t)| ≤
      D * (|f a| + |f b| + ∫ t in Set.Ioc a b, |deriv f t|) := by
  have h := prime_sum_discrepancy_weighted_variation (D := fun _ => D)
    ha hab f hd hc continuousOn_const hD
  rw [integral_mul_const] at h
  linarith

/-- The same PNT constant and lower threshold apply to every interval and
every differentiable weight above that threshold. -/
theorem prime_sum_discrepancy_four_logs :
    ∃ C T : ℝ, 0 ≤ C ∧ 2 ≤ T ∧ ∀ {a b : ℝ}, T ≤ a → a ≤ b → ∀ f : ℝ → ℝ,
      (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) → ContinuousOn (deriv f) (Set.Icc a b) →
      |(∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f k) -
        (∫ t in Set.Ioc a b, f t / Real.log t)| ≤
        |f a| * (C * (a / (Real.log a)^4)) + |f b| * (C * (b / (Real.log b)^4)) +
          ∫ t in Set.Ioc a b, |deriv f t| * (C * (t / (Real.log t)^4)) := by
  obtain ⟨C, hC, h⟩ := prime_counting_four_logs.exists_nonneg
  obtain ⟨T, hT⟩ := eventually_atTop.1 h.bound
  refine ⟨C, max T 2, hC, le_max_right _ _, ?_⟩
  intro a b ha hab f hd hc
  have ha' : 2 ≤ a := (le_max_right T 2).trans ha
  apply prime_sum_discrepancy_weighted_variation (D := fun t => C * (t / (Real.log t)^4))
    ha' hab f hd hc
  · apply continuousOn_const.mul
    apply continuousOn_id.div
    · intro t ht
      exact (Real.continuousAt_log (by linarith [ht.1] : t ≠ 0)).continuousWithinAt.pow 4
    · intro t ht
      exact pow_ne_zero _ (Real.log_pos (by linarith [ht.1])).ne'
  · intro t ht
    have ht' : 0 ≤ t := by linarith [ht.1]
    have hpos : 0 ≤ t / (Real.log t)^4 := div_nonneg ht' (by positivity)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hpos] using
      hT t (((le_max_left T 2).trans ha).trans ht.1)
/-- On a multiplicative window, inverse-linear decay of the weight and
inverse-quadratic decay of its derivative cost one logarithm in the Abel bound. -/
theorem prime_sum_discrepancy_log_window :
    ∃ C T : ℝ, 0 ≤ C ∧ 2 ≤ T ∧ ∀ {a b A B : ℝ}, T ≤ a → a ≤ b →
    0 ≤ A → 0 ≤ B → ∀ f : ℝ → ℝ,
      (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) → ContinuousOn (deriv f) (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, |f t| * t ≤ A) →
      (∀ t ∈ Set.Icc a b, |deriv f t| * t^2 ≤ B) →
      |(∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f k) -
        (∫ t in Set.Ioc a b, f t / Real.log t)| ≤
        C / (Real.log a)^4 * (2*A + B*(Real.log b-Real.log a)) := by
  obtain ⟨C,T,hC,hT,h⟩ := prime_sum_discrepancy_four_logs
  refine ⟨C,T,hC,hT,?_⟩
  intro a b A B ha hab hA hB f hd hc hf hf'
  have ha' : 1 < a := by linarith
  have hla := Real.log_pos ha'
  have hweight (t : ℝ) (ht : t ∈ Set.Icc a b) :
      C * (t / (Real.log t)^4) ≤ C / (Real.log a)^4 * t := by
    have ht' : 0 ≤ t := by linarith [ht.1]
    have hl := Real.log_le_log (by linarith : 0 < a) ht.1
    calc
      _ ≤ C * (t / (Real.log a)^4) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact div_le_div_of_nonneg_left ht' (by positivity) (pow_le_pow_left₀ hla.le hl 4)
      _ = _ := by ring
  have hend (t : ℝ) (ht : t ∈ Set.Icc a b) :
      |f t| * (C * (t / (Real.log t)^4)) ≤ C / (Real.log a)^4 * A := calc
    _ ≤ |f t| * (C / (Real.log a)^4 * t) := mul_le_mul_of_nonneg_left (hweight t ht) (abs_nonneg _)
    _ = C / (Real.log a)^4 * (|f t| * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf t ht) (by positivity)
  have hlog : (∫ t in Set.Ioc a b, 1/t) = Real.log b - Real.log a := by
    rw [← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      simpa [one_div] using Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)
    · apply ContinuousOn.intervalIntegrable_of_Icc hab
      exact continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1])
  have hder : (∫ t in Set.Ioc a b, |deriv f t| * (C * (t / (Real.log t)^4))) ≤
      (C / (Real.log a)^4 * B) * (Real.log b-Real.log a) := by
    rw [← hlog, ← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_
    · apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
      apply ContinuousOn.integrableOn_Icc
      apply hc.abs.mul
      apply continuousOn_const.mul
      apply continuousOn_id.div
      · intro t ht
        exact (Real.continuousAt_log (by linarith [ht.1] : t ≠ 0)).continuousWithinAt.pow 4
      · intro t ht
        exact pow_ne_zero _ (Real.log_pos (by linarith [ht.1])).ne'
    · apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
      apply ContinuousOn.integrableOn_Icc
      intro t ht
      have hn : t ≠ 0 := by linarith [ht.1]
      fun_prop (disch := assumption)
    · intro t ht
      have ht' : 0 < t := by linarith [ht.1]
      have htI : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
      calc
        _ ≤ |deriv f t| * (C / (Real.log a)^4 * t) := mul_le_mul_of_nonneg_left (hweight t htI) (abs_nonneg _)
        _ = C / (Real.log a)^4 * (|deriv f t| * t^2) / t := by field_simp <;> ring
        _ ≤ C / (Real.log a)^4 * B / t := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hf' t htI) (by positivity)) ht'.le
        _ = _ := by ring
  exact (h ha hab f hd hc).trans ((add_le_add (add_le_add (hend a ⟨le_rfl, hab⟩)
    (hend b ⟨hab, le_rfl⟩)) hder).trans_eq (by ring))

/-- On the central prime-square window, the four-log PNT gives the
three-log remainder uniformly over all weights with the two displayed bounds. -/
theorem prime_square_window_error :
    ∃ C Y : ℝ, 0 ≤ C ∧ 1 ≤ Y ∧ ∀ y ≥ Y, ∀ D ≥ (0:ℝ), ∀ f : ℝ → ℝ,
      let a := Real.exp (y/4)
      let b := Real.exp (3*y/4)
      (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) → ContinuousOn (deriv f) (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, |f t| * t ≤ D * Real.exp (y/2)) →
      (∀ t ∈ Set.Icc a b, |deriv f t| * t^2 ≤ D * Real.exp (y/2)) →
      |(∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f k) -
        (∫ t in Set.Ioc a b, f t / Real.log t)| ≤ C * D * Real.exp (y/2) / y^3 := by
  obtain ⟨C,T,hC,hT,h⟩ := prime_sum_discrepancy_log_window
  refine ⟨640*C,max 1 (4*Real.log T),by positivity,le_max_left _ _,?_⟩
  intro y hy D hD f a b hd hc hf hf'
  have hy' : 1 ≤ y := (le_max_left _ _).trans hy
  have hp : 0 < y := by linarith
  have ha : T ≤ a := by
    rw [← Real.exp_log (by linarith : 0 < T)]
    apply Real.exp_le_exp.mpr
    linarith [((le_max_right 1 (4*Real.log T)).trans hy)]
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  apply (h ha hab (by positivity) (by positivity) f hd hc hf hf').trans
  dsimp [a,b]
  rw [Real.log_exp,Real.log_exp]
  have H : 0 ≤ C * D * Real.exp (y/2) := by positivity
  calc
    _ = (C * D * Real.exp (y/2)) / y^4 * (512 + 128*y) := by field_simp <;> ring
    _ ≤ (C * D * Real.exp (y/2)) / y^4 * (640*y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp <;> ring
end FujiiPaper
