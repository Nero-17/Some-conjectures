import SmallScaleRace

open Real Set MeasureTheory
namespace FujiiPaper
noncomputable section

/-- Number of primes at most n in the indicated residue class modulo four. -/
def modFourCount (m n : ℕ) := Nat.count (fun p => p.Prime ∧ p % 4 = m) (n+1)

private abbrev Class (m : ℕ) := {p : ℕ // p.Prime ∧ p % 4 = m}

theorem exponential_count_integral (P : ℕ → Prop) [DecidablePred P] (hP : ∀ p, P p → 0 < p) {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    (∑' p : {p : ℕ // P p}, exp (-((p.val/X)^a))) =
      ∫ u in Ioi (0:ℝ), (Nat.count P (⌊X*u^a⁻¹⌋₊+1) : ℝ)*exp (-u) := by
  let F := fun (p : ℕ) => (Ici (((p:ℝ)/X)^a)).indicator (fun u : ℝ => exp (-u))
  let μ := volume.restrict (Ioi (0:ℝ))
  have val (p : {p : ℕ // P p}) : (∫ u, F p.val u ∂μ) = exp (-((p.val/X)^a)) := by
    have hp : 0 < ((p.val:ℝ)/X)^a := rpow_pos_of_pos (div_pos (by exact_mod_cast hP p.val p.property) hX) _
    dsimp only [F,μ]
    rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (show Ici (((p.val:ℝ)/X)^a) ⊆ Ioi 0 from fun _ hx => hp.trans_le hx),
      integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]
  have nn (p : ℕ) (u : ℝ) : 0 ≤ F p u :=
    indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hsum := (summable_exp_neg_mul_nat_rpow ha (inv_pos.mpr (rpow_pos_of_pos hX a))).subtype {p : ℕ | P p}
  have hexp : Summable (fun p : {p : ℕ // P p} => exp (-((p.val/X)^a))) := by
    apply hsum.congr; intro p; dsimp only [Function.comp_apply]
    rw [div_rpow (Nat.cast_nonneg _) hX.le,div_eq_inv_mul]
  have hi := integral_tsum_of_summable_integral_norm (μ := μ) (F := fun p : {p : ℕ // P p} => F p.val)
    (fun p => Integrable.of_integral_ne_zero ((val p).trans_ne (exp_pos _).ne'))
    (by simpa only [Real.norm_of_nonneg (nn _ _),val] using hexp)
  simp_rw [val] at hi
  rw [hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  let t := X*u^a⁻¹
  have ht : 0 ≤ t := mul_nonneg hX.le (rpow_pos_of_pos hu _).le
  have test (p : ℕ) : u ∈ Ici (((p:ℝ)/X)^a) ↔ p ≤ ⌊t⌋₊ := by
    rw [Nat.le_floor_iff ht]
    change ((p:ℝ)/X)^a ≤ u ↔ (p:ℝ) ≤ X*u^a⁻¹
    rw [← le_rpow_inv_iff_of_pos (div_nonneg (Nat.cast_nonneg _) hX.le) hu.le ha,
      div_le_iff₀ hX,mul_comm X]
  let primes := (Finset.range (⌊t⌋₊+1)).filter (fun p => P p)
  change (∑' p : {p : ℕ // p ∈ {p : ℕ | P p}}, F p.val u) = _
  rw [tsum_subtype {p : ℕ | P p} (fun p => F p u),tsum_eq_sum (s := primes)]
  · have eqv (p : ℕ) (hp : p ∈ primes) :
        {p : ℕ | P p}.indicator (fun p => F p u) p = exp (-u) := by
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
      rw [indicator_of_mem (s := {p : ℕ | P p}) h2]
      exact indicator_of_mem ((test p).mpr (by simpa using h1)) _
    rw [Finset.sum_congr rfl eqv,Finset.sum_const,nsmul_eq_mul]
    simp only [Nat.count_eq_card_filter_range]; rfl
  · intro p hp
    by_cases hc : P p
    · rw [indicator_of_mem (s := {p : ℕ | P p}) hc]
      apply indicator_of_notMem
      intro h
      exact hp (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((test p).mp h)),hc⟩)
    · exact indicator_of_notMem (s := {p : ℕ | P p}) hc _

private theorem class_count_integral (m : ℕ) {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    (∑' p : Class m, exp (-((p.val/X)^a))) =
      ∫ u in Ioi (0:ℝ), (modFourCount m ⌊X*u^a⁻¹⌋₊ : ℝ)*exp (-u) :=
  exponential_count_integral _ (fun _ hp => hp.1.pos) ha hX

theorem modFourCount_weight_integrable {a X : ℝ} (ha : 0 < a) (hX : 0 < X) (m p : ℕ)
    (hp : p.Prime ∧ p % 4 = m) : IntegrableOn (fun u : ℝ =>
      (modFourCount m ⌊X*u^a⁻¹⌋₊ : ℝ)*exp (-u)) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    change (∫ u in Ioi (0:ℝ), (modFourCount m ⌊X*u^a⁻¹⌋₊ : ℝ)*exp (-u)) ≠ 0
    rw [← class_count_integral m ha hX]
    exact ((exponential_class_summable m ha hX).tsum_pos (fun _ => (exp_pos _).le) ⟨p,hp⟩ (exp_pos _)).ne'

/-- Exact counting-function integral for the first-order race at every positive scale. -/
theorem race_eq_count_integral (kernel : MellinFamily) {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    race kernel a 1 X = ∫ u in Ioi (0:ℝ),
      ((modFourCount 1 ⌊X*u^a⁻¹⌋₊ : ℝ) - modFourCount 3 ⌊X*u^a⁻¹⌋₊)*exp (-u) := by

  have eqk (m : ℕ) (p : Class m) : kernel.K a 1 (p.val/X) = exp (-((p.val/X)^a)) :=
    first_order_kernel_eq kernel ha (div_pos (by exact_mod_cast p.property.1.pos) hX)
  unfold race
  simp_rw [eqk,class_count_integral _ ha hX,sub_mul]
  exact (integral_sub (modFourCount_weight_integrable ha hX 1 5 (by decide)) (modFourCount_weight_integrable ha hX 3 3 (by decide))).symm

/-- Signed count with the sign convention of the prime sum. -/
def modFourLead (n : ℕ) : ℤ := (modFourCount 1 n : ℤ) - modFourCount 3 n

private def countStep (p : ℕ) : ℤ :=
  (if p.Prime ∧ p % 4 = 1 then 1 else 0) - (if p.Prime ∧ p % 4 = 3 then 1 else 0)

private theorem lead_succ (n : ℕ) : modFourLead (n+1) = modFourLead n + countStep (n+1) := by
  simp only [modFourLead,modFourCount,Nat.count_succ,countStep,Nat.cast_add]
  split_ifs <;> push_cast <;> ring

private def countScan : ℕ → ℕ → ℤ → Bool
  | 0, _, c => decide (c ≤ 0)
  | k+1, n, c => decide (c ≤ 0) && countScan k (n+1) (c + countStep (n+1))

private theorem countScan_sound (k n : ℕ) (h : countScan k n (modFourLead n) = true) :
    ∀ j, n ≤ j → j ≤ n+k → modFourLead j ≤ 0 := by
  induction k generalizing n with
  | zero =>
    simp only [countScan,decide_eq_true_eq] at h
    intro j hj hle; exact (show j = n by omega) ▸ h
  | succ k ih =>
    simp only [countScan,Bool.and_eq_true,decide_eq_true_eq,← lead_succ] at h
    intro j hj hle
    rcases eq_or_lt_of_le hj with rfl|hj
    · exact h.1
    · exact ih _ h.2 _ (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- For scales at most 600 the cutoff 1200 already puts the discarded mass
beyond exponential parameter 1024 for every exponent at least ten. -/
theorem modFourLead_nonpositive_to_1200 {n : ℕ} (hn : n ≤ 1200) : modFourLead n ≤ 0 := by
  have h : countScan 1200 0 0 = true := by decide +kernel
  apply countScan_sound 1200 0 _ n (Nat.zero_le _) hn
  exact h

theorem modFourLead_first_gap {n : ℕ} (hl : 3 ≤ n) (hu : n < 5) : modFourLead n = -1 := by
  interval_cases n <;> decide

end
end FujiiPaper
