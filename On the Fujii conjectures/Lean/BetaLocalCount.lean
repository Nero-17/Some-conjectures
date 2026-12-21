import DiskZeroCount
import BetaGrowth

open Set
namespace FujiiPaper

/-- Uniform local zero count in the right half of the critical strip.
The sum counts multiplicity, and the constant is independent of the height. -/
theorem beta_local_zero_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (S : Finset ℂ),
      (∀ z ∈ S, 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im-T| ≤ 1) →
      ((∑ z ∈ S, betaMultiplicity z : ℕ) : ℝ) ≤ C * Real.log (2+|T|) := by
  obtain ⟨b,hb,hlower⟩ := beta_uniform_right_half_plane
  let σ := b+4
  have hσ : 6 ≤ σ := by dsimp [σ]; linarith
  let R := σ-1/8
  let q := (σ-1/4)/R
  have hR : 0 < R := by dsimp [R]; linarith
  have hq : 0 < q := div_pos (by linarith) hR
  have hq' : q < 1 := by dsimp [q]; rw [div_lt_one hR]; dsimp [R]; linarith
  have hqr : q*R = σ-1/4 := div_mul_cancel₀ _ hR.ne'
  have hd := neg_pos.mpr (Real.log_neg hq hq')
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < Real.log (32*σ) := Real.log_pos (by linarith)
  refine ⟨(Real.log (32*σ)/Real.log 2+1)/(-Real.log q), by positivity, fun T S hS => ?_⟩
  let c : ℂ := ⟨σ,T⟩
  have hcenter := (hlower c (by change b ≤ b+4; linarith)).1
  have hc : dirichletBeta c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hin (z : ℂ) (hz : z ∈ S) : ‖z-c‖ ≤ q*R := by
    obtain ⟨ha,ha',hy⟩ := hS z hz
    rw [hqr]
    have hsq := Complex.sq_norm (z-c)
    rw [Complex.normSq_apply] at hsq
    change ‖z-c‖^2 = (z.re-σ)*(z.re-σ) + (z.im-T)*(z.im-T) at hsq
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
    rw [hsq]
    have hx : (σ-z.re)^2 ≤ (σ-1/2)^2 :=
      (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
    have hy' : (z.im-T)^2 ≤ 1^2 := (sq_le_sq).mpr (by simpa using hy)
    calc
      _ = (σ-z.re)^2 + (z.im-T)^2 := by ring
      _ ≤ (σ-1/2)^2 + 1^2 := add_le_add hx hy'
      _ ≤ _ := by
        rw [show (σ-1/4)^2 = (σ-1/2)^2 + 1^2 + (σ/2-19/16) by ring]
        apply le_add_of_nonneg_right
        change 0 ≤ (b+4)/2-19/16
        linarith only [hb]
  have hboundary (z : ℂ) (hz : ‖z-c‖ = R) : ‖dirichletBeta z‖ ≤ 8*(2*σ+|T|) := by
    have hre := (abs_le.mp (Complex.abs_re_le_norm (z-c))).1
    rw [hz] at hre
    change -(σ-1/8) ≤ z.re-σ at hre
    have hcn := Complex.norm_le_abs_re_add_abs_im c
    change ‖c‖ ≤ |σ|+|T| at hcn
    rw [abs_of_nonneg (by linarith)] at hcn
    have hnorm := norm_add_le (z-c) c
    rw [sub_add_cancel, hz] at hnorm
    apply (dirichletBeta_growth (by linarith : 0 < z.re)).trans
    rw [div_le_iff₀ (by linarith)]
    dsimp only [R] at hnorm
    calc
      ‖z‖ ≤ (σ-1/8)+(σ+|T|) := hnorm.trans (add_le_add_right hcn _)
      _ ≤ 2*σ+|T| := by linarith only
      _ = 8*(2*σ+|T|)*(1/8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith [abs_nonneg T])
  have h := beta_disk_count_bound S c hR hq hq' hc hin hboundary
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hcenter
  have hcmp : 8*(2*σ+|T|) ≤ 16*σ*(2+|T|) := by
    nlinarith [mul_nonneg (show 0 ≤ 16*σ-8 by linarith) (abs_nonneg T)]
  have hM := Real.log_le_log (by linarith [abs_nonneg T] : 0 < 8*(2*σ+|T|)) hcmp
  rw [Real.log_mul (by linarith : 16*σ ≠ 0) (by linarith [abs_nonneg T] : 2+|T| ≠ 0)] at hM
  have he : Real.log (32*σ) = Real.log (16*σ) + Real.log 2 := by
    rw [← Real.log_mul (by linarith : 16*σ ≠ 0) (by norm_num)]; ring_nf
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at hlog
  have hT := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ 2+|T| by linarith [abs_nonneg T])
  have hrat := mul_le_mul_of_nonneg_left hT (div_nonneg hA.le h₂.le)
  rw [div_mul_cancel₀ _ h₂.ne'] at hrat
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  nlinarith

def betaWindowZeros (T : ℝ) : Set ℂ :=
  {z | dirichletBeta z = 0 ∧ 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im-T| ≤ 1}

theorem betaWindowZeros_finite (T : ℝ) : (betaWindowZeros T).Finite := by
  apply (beta_zeros_finite_on_compact (isCompact_closedBall (0:ℂ) (2+|T|))).subset
  intro z hz
  obtain ⟨he,hr,hr',hi⟩ := hz
  refine ⟨?_, he⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have him := abs_add_le (z.im-T) T
  rw [sub_add_cancel] at him
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg (by linarith : 0 ≤ z.re)] at h
  linarith

theorem beta_window_count :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ,
      ((∑ z ∈ (betaWindowZeros_finite T).toFinset, betaMultiplicity z : ℕ) : ℝ) ≤
        C * Real.log (2+|T|) ∧
      ((betaWindowZeros T).ncard : ℝ) ≤ C * Real.log (2+|T|) := by
  classical
  obtain ⟨C,hC,h⟩ := beta_local_zero_count
  refine ⟨C,hC,fun T => ?_⟩
  let S := (betaWindowZeros_finite T).toFinset
  have hz (z : ℂ) (hz : z ∈ S) : z ∈ betaWindowZeros T := (betaWindowZeros_finite T).mem_toFinset.mp hz
  have hb := h T S (fun z hmem => (hz z hmem).2)
  refine ⟨hb, le_trans ?_ hb⟩
  apply Nat.cast_le.mpr
  rw [Set.ncard_eq_toFinset_card _ (betaWindowZeros_finite T)]
  change S.card ≤ ∑ z ∈ S, betaMultiplicity z
  calc
    S.card = ∑ _z ∈ S, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun z hmem =>
      (betaMultiplicity_pos_iff z).mpr (hz z hmem).1)

end FujiiPaper
