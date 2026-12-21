import BetaReal

open Set Filter
open scoped Topology
namespace FujiiPaper

/-- On a far-right vertical line the tail after the first coefficient
decays uniformly in height. The constant depends only on the series at 2. -/
theorem dirichlet_tail_right_bound {c : ℕ → ℂ} (hc : LSeriesSummable c 2) {s : ℂ}
    (hs : 2 ≤ s.re) :
    ‖LSeries c s - c 1‖ ≤
      (∑' k : ℕ, ‖LSeries.term c 2 (k+2)‖) * (2:ℝ)^(2-s.re) := by
  have hline : LSeriesSummable c s := hc.of_re_le_re (by simpa using hs)
  have htail : (∑' k, LSeries.term c s (k+2)) = LSeries c s - c 1 := by
    have h := hline.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      LSeries.term_zero] at h
    rw [LSeries.term_of_ne_zero (by decide : (1:ℕ) ≠ 0)] at h
    simp only [Nat.cast_one, Complex.one_cpow, div_one] at h
    change _ = (∑' k, LSeries.term c s k) - c 1
    rw [← h]
    abel
  rw [← htail]
  have hsum := (summable_nat_add_iff 2).mpr hc.norm
  have hnorm := (summable_nat_add_iff 2).mpr hline.norm
  apply (norm_tsum_le_tsum_norm hnorm).trans
  rw [← tsum_mul_right]
  apply Summable.tsum_le_tsum _ hnorm (hsum.mul_right _)
  intro k
  let n : ℝ := ((k+2 : ℕ) : ℝ)
  have hn : (2:ℝ) ≤ n := by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp : 0 < n := by linarith
  simp only [LSeries.norm_term_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
    if_false]
  change ‖c (k+2)‖ / n^s.re ≤ ‖c (k+2)‖ / n^(2:ℝ) * (2:ℝ)^(2-s.re)
  have he : ‖c (k+2)‖ / n^s.re = ‖c (k+2)‖ / n^(2:ℝ) * n^(2-s.re) := by
    rw [Real.rpow_sub hp]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hp s.re), ne_of_gt (Real.rpow_pos_of_pos hp 2)]
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hn (by linarith))
    (div_nonneg (norm_nonneg _) (Real.rpow_nonneg hp.le _))

theorem beta_right_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ s.re →
      ‖dirichletBeta s - 1‖ ≤ C * (2:ℝ)^(2-s.re) ∧
      ‖-deriv dirichletBeta s / dirichletBeta s‖ ≤ C * (2:ℝ)^(2-s.re) := by
  let c := fun k : ℕ => (ZMod.χ₄ (k : ZMod 4) : ℂ)
  let d := fun k : ℕ => c k * (ArithmeticFunction.vonMangoldt k : ℂ)
  have hc : LSeriesSummable c 2 := ZMod.LSeriesSummable_of_one_lt_re
    (fun k : ZMod 4 => (ZMod.χ₄ k : ℂ)) (by norm_num)
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hd : LSeriesSummable d 2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by norm_num)
  let A := fun f : ℕ → ℂ => ∑' k : ℕ, ‖LSeries.term f 2 (k+2)‖
  have hA (f : ℕ → ℂ) : 0 ≤ A f := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨1 + A c + A d, by linarith [hA c, hA d], fun s hs => ?_⟩
  have hs' : 1 < s.re := by linarith
  have hb := dirichlet_tail_right_bound hc hs
  have hl := dirichlet_tail_right_bound hd hs
  change ‖LSeries c s - c 1‖ ≤ A c * _ at hb
  change ‖LSeries d s - d 1‖ ≤ A d * _ at hl
  have h₁ : c 1 = 1 := by simp [c]
  have h₂ : d 1 = 0 := by simp [d]
  rw [h₁] at hb
  rw [h₂, sub_zero] at hl
  constructor
  · rw [dirichletBeta, ZMod.LFunction_eq_LSeries _ hs']
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith [hA d]) (by positivity))
  · rw [dirichletBeta, ← beta_vonMangoldt_LSeries hs']
    exact hl.trans (mul_le_mul_of_nonneg_right (by linarith [hA c]) (by positivity))

/-- A single abscissa gives a height-independent lower bound for the centres
of the disks used to count zeros. -/
theorem beta_uniform_right_half_plane :
    ∃ σ : ℝ, 2 ≤ σ ∧ ∀ s : ℂ, σ ≤ s.re → 1/2 ≤ ‖dirichletBeta s‖ ∧ ‖dirichletBeta s‖ ≤ 3/2 := by
  obtain ⟨C, hC, h⟩ := beta_right_bounds
  obtain ⟨n, hn⟩ := exists_nat_gt (2*C)
  have hn' : (n:ℝ) ≤ (2:ℝ)^n := by
    exact_mod_cast (show n ≤ 2^n by have := Nat.lt_two_pow_self (n := n); omega)
  refine ⟨2+(n:ℝ), by linarith [Nat.cast_nonneg (α := ℝ) n], fun s hs => ?_⟩
  have hs' : 2 ≤ s.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : (2:ℝ)^(2-s.re) ≤ (2:ℝ)^(-(n:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast] at hp
  have hb := ((h s hs').1).trans (mul_le_mul_of_nonneg_left hp hC.le)
  have hc : C * ((2:ℝ)^n)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hh := hb.trans hc
  have hnorm := abs_norm_sub_norm_le (dirichletBeta s) (1:ℂ)
  rw [norm_one] at hnorm
  rcases abs_le.mp (hnorm.trans hh) with ⟨h₁,h₂⟩
  constructor <;> linarith

/-- On the shifted contour of Section 2 the large-u tail is uniform in height. -/
theorem beta_shifted_log_derivative_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ) (u : ℝ), 0 ≤ s.re → 2 ≤ u →
      ‖-deriv dirichletBeta (s+u) / dirichletBeta (s+u)‖ ≤ C * (2:ℝ)^(-u) := by
  obtain ⟨C, hC, hb⟩ := beta_right_bounds
  refine ⟨C * (2:ℝ)^(2:ℝ), by positivity, fun s u hs hu => ?_⟩
  have hz : 2 ≤ (s+(u:ℂ)).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
  apply ((hb _ hz).2).trans
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simp only [Complex.add_re, Complex.ofReal_re]
  linarith

end FujiiPaper
