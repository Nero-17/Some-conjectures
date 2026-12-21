import MellinUniqueness

open Real Set
namespace FujiiPaper
noncomputable section

private def smallWeight (a X t : ℝ) := exp (-((t/X)^a))

private theorem small_scale_majorant {a X : ℝ} (ha : 10 ≤ a) (hX : 0 < X) (h29 : X ≤ 29)
    (j : ℕ) : smallWeight a X (29+4*j) ≤ smallWeight a X 19 *
      exp (-(1-(19/29:ℝ)^10)) * exp (-(40/29:ℝ))^j := by
  let u : ℝ := 4*j/29
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hc : 1-(19/29:ℝ)^10 + 40*j/29 ≤ (1+u)^a-(19/29:ℝ)^a := by
    have h₁ := rpow_le_rpow_of_exponent_le (show 1 ≤ 1+u by linarith) ha
    have h₂ := rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (19/29:ℝ)) (by norm_num : (19/29:ℝ) ≤ 1) ha
    have hpow (n : ℕ) : 1+n*u ≤ (1+u)^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Nat.cast_succ]
        nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+u),
          mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (sq_nonneg u)]
    norm_num at h₁ h₂
    have hb := hpow 10
    dsimp [u] at *
    push_cast at hb
    linarith
  have hfac := rpow_le_rpow_of_exponent_le (show 1 ≤ 29/X from (one_le_div hX).mpr h29)
    (show 0 ≤ a by linarith)
  rw [rpow_zero] at hfac
  have hn : 0 ≤ 1-(19/29:ℝ)^10 + 40*j/29 := by
    have : (19/29:ℝ)^10 ≤ 1 := by norm_num
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := mul_le_mul hc hfac zero_le_one (hn.trans hc)
  rw [mul_one,sub_mul,← mul_rpow (by linarith : 0 ≤ 1+u) (by positivity),
    ← mul_rpow (by norm_num : 0 ≤ (19/29:ℝ)) (by positivity)] at h
  have he : (1+u)*(29/X) = (29+4*j)/X := by dsimp [u]; ring
  rw [he,show (19/29:ℝ)*(29/X) = 19/X by ring] at h
  simp only [smallWeight,← exp_nat_mul,← exp_add,exp_le_exp]
  linarith

private theorem small_geometric_constant :
    exp (-(1-(19/29:ℝ)^10)) * (1-exp (-(40/29:ℝ)))⁻¹ < 1/2 := by
  have exp_bound {v L : ℝ} (hv : 0 ≤ v) (hL : 0 < L)
      (h : 1/L < ∑ i ∈ Finset.range 8, v^i/(i.factorial:ℝ)) : exp (-v) < L := by
    rw [exp_neg, ← one_div, div_lt_iff₀ (exp_pos _)]
    linarith [(div_lt_iff₀ hL).mp (h.trans_le (sum_le_exp_of_nonneg hv 8))]
  have h₁ : exp (-(1-(19/29:ℝ)^10)) < 374/1000 :=
    exp_bound (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ,Nat.factorial])
  have h₂ : exp (-(40/29:ℝ)) < 252/1000 :=
    exp_bound (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ,Nat.factorial])
  rw [← div_eq_mul_inv,div_lt_iff₀ (by linarith)]
  linarith

private abbrev RaceClass (m : ℕ) := {p : ℕ // p.Prime ∧ p % 4 = m}

/-- At every scale up to 29 the prime 19 supplies an explicit negative margin,
uniformly over the full range of sharp exponents in the endpoint argument. -/
theorem first_order_small_scale_margin (kernel : MellinFamily) {a X : ℝ}
    (ha : 10 ≤ a) (hX : 0 < X) (h29 : X ≤ 29) :
    race kernel a 1 X < -(1/2)*exp (-((19/X)^a)) := by
  classical
  let w := smallWeight a X
  have ha' : 0 < a := by linarith
  have hs (m : ℕ) : Summable (fun p : RaceClass m => w p.val) := exponential_class_summable m ha' hX
  have wp (t : ℝ) : 0 < w t := exp_pos _
  have wa {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) : w u ≤ w t := by
    exact exp_le_exp.mpr (neg_le_neg (rpow_le_rpow (div_nonneg ht hX.le)
      (div_le_div_of_nonneg_right htu hX.le) ha'.le))
  have ek (m : ℕ) (p : RaceClass m) : kernel.K a 1 (p.val/X) = w p.val :=
    first_order_kernel_eq kernel ha' (div_pos (by exact_mod_cast p.property.1.pos) hX)
  let p5 : RaceClass 1 := ⟨5,by decide⟩
  let p13 : RaceClass 1 := ⟨13,by decide⟩
  let p17 : RaceClass 1 := ⟨17,by decide⟩
  let front : Finset (RaceClass 1) := {p5,p13,p17}
  let tail := {p : RaceClass 1 // p ∉ front}
  let index := fun p : tail => (p.val.val-29)/4
  have rep (p : tail) : p.val.val = 29+4*index p := by
    have hp := p.val.property
    have hex := p.property
    have h5 : p.val.val ≠ 5 := fun he => hex (by simp [front,show p.val = p5 from Subtype.ext he])
    have h13 : p.val.val ≠ 13 := fun he => hex (by simp [front,show p.val = p13 from Subtype.ext he])
    have h17 : p.val.val ≠ 17 := fun he => hex (by simp [front,show p.val = p17 from Subtype.ext he])
    have low : ∀ n : ℕ, n < 29 → n.Prime → n % 4 = 1 → n = 5 ∨ n = 13 ∨ n = 17 := by
      intro n hn; interval_cases n <;> decide
    have h29p : 29 ≤ p.val.val := by
      by_contra! H
      rcases low _ H hp.1 hp.2 with h|h|h <;> contradiction
    dsimp [index]; omega
  let q := exp (-(40/29:ℝ))
  let C := w 19 * exp (-(1-(19/29:ℝ)^10))
  have hq : q < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hg := summable_geometric_of_lt_one (exp_pos _).le hq
  have ht : (∑' p : tail, w p.val.val) ≤ ∑' j : ℕ, C*q^j := by
    apply Summable.tsum_le_tsum_of_inj index
    · intro p v h
      exact Subtype.ext (Subtype.ext (by rw [rep p,rep v,h]))
    · intro j _; dsimp [C,q,w,smallWeight]; positivity
    · intro p
      have he : (p.val.val:ℝ) = 29+4*(index p:ℝ) := by exact_mod_cast rep p
      rw [he]; exact small_scale_majorant ha hX h29 _
    · exact (hs 1).subtype _
    · exact hg.mul_left C
  rw [hg.tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le hq] at ht
  have hm : (∑' p : tail, w p.val.val) < w 19 * (1/2) := by
    apply ht.trans_lt
    dsimp only [C,q]
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left small_geometric_constant (wp _)
  let negs : Finset (RaceClass 3) := {⟨3,by decide⟩,⟨7,by decide⟩,⟨11,by decide⟩,⟨19,by decide⟩}
  have neg := (hs 3).sum_le_tsum negs (fun i _ => (wp _).le)
  have frontsum := (hs 1).sum_add_tsum_subtype_compl front
  have fval : (∑ i ∈ front, w i.val) = w 5+w 13+w 17 := by
    simp [front,p5,p13,p17]; ring
  have nval : (∑ i ∈ negs, w i.val) = w 3+w 7+w 11+w 19 := by
    simp [negs]; ring
  rw [fval] at frontsum
  rw [nval] at neg
  unfold race
  simp_rw [ek]
  change _ < -(1/2)*w 19
  linarith [wa (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 5),
    wa (by norm_num : (0:ℝ) ≤ 7) (by norm_num : (7:ℝ) ≤ 13),
    wa (by norm_num : (0:ℝ) ≤ 11) (by norm_num : (11:ℝ) ≤ 17)]

end
end FujiiPaper
