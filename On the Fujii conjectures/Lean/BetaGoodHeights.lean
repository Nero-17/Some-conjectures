import BetaLocalCount

open Set
namespace FujiiPaper

/-- A common height for the two horizontal contour segments. -/
theorem beta_good_heights :
    ∃ k : ℝ, 0 < k ∧ ∀ T : ℝ, ∃ H ∈ Ioo (T-1/2) (T+1/2),
      ∀ z : ℂ, dirichletBeta z = 0 → 1/2 ≤ z.re → z.re ≤ 1 →
        k / Real.log (2+|T|) ≤ |H-z.im| ∧ k / Real.log (2+|T|) ≤ |H+z.im| := by
  classical
  obtain ⟨C,hC,hcount⟩ := beta_window_count
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := 4*C+4/Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1/D, by positivity, fun T => ?_⟩
  let S := fun t : ℝ => (betaWindowZeros_finite t).toFinset
  let B := ((S T).image Complex.im) ∪ ((S (-T)).image (fun z : ℂ => -z.im))
  let L := Real.log (2+|T|)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg T])
  have hl : 0 < L := h₂.trans_le hL
  have hc (t : ℝ) : ((S t).card:ℝ) ≤ C * Real.log (2+|t|) := by
    simpa only [S, ← Set.ncard_eq_toFinset_card] using (hcount t).2
  have hcard : (B.card:ℝ) ≤ 2*C*L := by
    have hh : B.card ≤ (S T).card + (S (-T)).card :=
      (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hr : (B.card:ℝ) ≤ ((S T).card:ℝ) + ((S (-T)).card:ℝ) := by exact_mod_cast hh
    have hn := hc (-T)
    rw [abs_neg] at hn
    dsimp [L]
    linarith [hc T]
  obtain ⟨H,hH,hgap⟩ := exists_height_separated B (show T-1/2<T+1/2 by linarith)
  have hd : 2*((B.card:ℝ)+2) ≤ D*L := by
    have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4/Real.log 2 by positivity)
    rw [div_mul_cancel₀ _ h₂.ne'] at hh
    dsimp only [D]
    nlinarith only [hh,hcard]
  have hg : 1/D/L ≤ 1/(2*((B.card:ℝ)+2)) := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) hd
  have hdist (y : ℝ) (hmem : |y-T| ≤ 1 → y ∈ B) : 1/D/L ≤ |H-y| := by
    by_cases hy : |y-T| ≤ 1
    · apply hg.trans
      simpa only [show T+1/2-(T-1/2)=1 by ring] using hgap y (hmem hy)
    · have hn : 1 < |y-T| := lt_of_not_ge hy
      have h' := abs_add_le (y-H) (H-T)
      rw [sub_add_sub_cancel, abs_sub_comm y H] at h'
      have ht : |H-T| ≤ 1/2 := abs_le.mpr ⟨by linarith [hH.1], by linarith [hH.2]⟩
      apply hg.trans
      have hh : 1/(2*((B.card:ℝ)+2)) ≤ 1/2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith [Nat.cast_nonneg (α := ℝ) B.card]
      exact hh.trans (by linarith)
  refine ⟨H,hH,fun z hz hr hr' => ⟨hdist z.im (fun hy => ?_), ?_⟩⟩
  · apply Finset.mem_union_left
    exact Finset.mem_image_of_mem _ ((betaWindowZeros_finite T).mem_toFinset.mpr ⟨hz,hr,hr',hy⟩)
  · rw [← sub_neg_eq_add H z.im]
    apply hdist
    intro hy
    apply Finset.mem_union_right
    apply Finset.mem_image_of_mem
    apply (betaWindowZeros_finite (-T)).mem_toFinset.mpr
    refine ⟨hz,hr,hr',?_⟩
    rw [sub_neg_eq_add, ← abs_neg (z.im+T), neg_add, ← sub_eq_add_neg]
    exact hy

/-- On a horizontal segment separated from the ordinates by d, the local
principal parts cost only a factor 1/d above the zero count. -/
theorem beta_local_pole_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ) (d : ℝ), 0 < d →
      (∀ z ∈ betaWindowZeros s.im, d ≤ |s.im-z.im|) →
      ‖∑ z ∈ (betaWindowZeros_finite s.im).toFinset,
        (betaMultiplicity z : ℂ)/(s-z)‖ ≤ C * Real.log (2+|s.im|)/d := by
  classical
  obtain ⟨C,hC,h⟩ := beta_window_count
  refine ⟨C,hC,fun s d hd hsep => ?_⟩
  let S := (betaWindowZeros_finite s.im).toFinset
  calc
    _ ≤ ∑ z ∈ S, ‖(betaMultiplicity z:ℂ)/(s-z)‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ S, (betaMultiplicity z:ℝ)/d := by
      apply Finset.sum_le_sum
      intro z hz
      rw [norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd
      exact (hsep z ((betaWindowZeros_finite s.im).mem_toFinset.mp hz)).trans
        (Complex.abs_im_le_norm (s-z))
    _ = ((∑ z ∈ S, betaMultiplicity z : ℕ):ℝ)/d := by
      simp only [Nat.cast_sum, Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (h s.im).1 hd.le

end FujiiPaper
