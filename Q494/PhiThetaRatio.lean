import Q494.SunEta
import Q494.EtaCMPositive

namespace Q494.Modular
open Q494.Eta Complex Function Filter Topology
noncomputable section

def axisU (y : ℝ) : ℝ := (sunU (I * (y : ℂ))).re

private theorem factor_mono {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x < 1) :
    (1 - x) / (1 - x^5) ≤ (1 - y) / (1 - y^5) := by
  have hx0 : 0 ≤ x := hy.trans hxy
  have hy1 := hxy.trans_lt hx
  have hx5 : x^5 < 1 := pow_lt_one₀ hx0 hx (by decide)
  have hy5 : y^5 < 1 := pow_lt_one₀ hy hy1 (by decide)
  rw [div_le_div_iff₀ (sub_pos.mpr hx5) (sub_pos.mpr hy5)]
  calc
    (1 - x) * (1 - y^5) =
        ((1 - x) * (1 - y)) * (1 + y + y^2 + y^3 + y^4) := by ring
    _ ≤ ((1 - x) * (1 - y)) * (1 + x + x^2 + x^3 + x^4) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr hx.le)
        (sub_nonneg.mpr hy1.le))
      exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl hxy)
        (pow_le_pow_left₀ hy hxy 2)) (pow_le_pow_left₀ hy hxy 3))
        (pow_le_pow_left₀ hy hxy 4)
    _ = (1 - y) * (1 - x^5) := by ring

private def nomeR (y : ℝ) := Real.exp (-(2 * Real.pi * y))
private def prodR (y : ℝ) := ∏' n : ℕ, (1 - nomeR y ^ (n+1))

private theorem nome_lt {y : ℝ} (hy : 0 < y) : nomeR y < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))

private theorem prod_limit {y : ℝ} (hy : 0 < y) :
    Tendsto (fun s : Finset ℕ => ∏ n ∈ s, (1 - nomeR y ^ (n+1))) atTop (𝓝 (prodR y)) := by
  have hm : Multipliable (fun n : ℕ => 1 - nomeR y ^ (n+1)) := by
    simp_rw [sub_eq_add_neg]
    apply multipliable_one_add_of_summable (f := fun n : ℕ => -(nomeR y ^ (n+1)))
    have hp : 0 < nomeR y := Real.exp_pos _
    simpa only [norm_neg, norm_pow, Real.norm_eq_abs, abs_of_pos hp] using
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hp.le (nome_lt hy))
  exact hm.hasProd

private theorem etaR {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (y * I) = ((Real.exp (-(2 * Real.pi * y) / 24) * prodR y : ℝ) : ℂ) := by
  have hq (h : ℝ) :
      Periodic.qParam h (y * I) = (Real.exp (-(2 * Real.pi * y) / h) : ℂ) := by
    rw [Periodic.qParam, Complex.ofReal_exp]
    push_cast
    congr 1
    rw [show 2 * (Real.pi : ℂ) * I * (y * I) =
      2 * Real.pi * y * (I * I) by ring, Complex.I_mul_I]
    ring
  unfold ModularForm.eta
  rw [hq, Complex.ofReal_mul]
  congr 1
  unfold ModularForm.eta_q
  simp_rw [hq, div_one]
  have ht : HasProd (fun n : ℕ => 1 - (nomeR y : ℂ) ^ (n+1)) (prodR y : ℂ) := by
    change Tendsto (fun s : Finset ℕ => ∏ n ∈ s, (1 - (nomeR y : ℂ) ^ (n+1))) atTop _
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (prod_limit hy)).congr'
    filter_upwards [] with s
    simp [Complex.ofReal_prod]
  exact ht.tprod_eq

private theorem prod_pos {y : ℝ} (hy : 0 < y) : 0 < prodR y := by
  obtain ⟨v,hv,e⟩ := eta_imaginary_positive y hy
  rw [etaR hy, Complex.ofReal_inj] at e
  exact pos_of_mul_pos_right (e.symm ▸ hv : 0 < Real.exp (-(2 * Real.pi * y) / 24) * prodR y)
    (Real.exp_pos _).le

private theorem ratio_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    prodR a / prodR (5*a) ≤ prodR b / prodR (5*b) := by
  have hb := ha.trans_le hab
  have lim {y : ℝ} (hy : 0 < y) := (prod_limit hy).div
    (prod_limit (show 0 < 5*y by positivity)) (prod_pos (show 0 < 5*y by positivity)).ne'
  apply le_of_tendsto_of_tendsto (lim ha) (lim hb)
  filter_upwards [] with s
  change (∏ n ∈ s, (1 - nomeR a ^ (n+1))) / (∏ n ∈ s, (1 - nomeR (5*a) ^ (n+1))) ≤
    (∏ n ∈ s, (1 - nomeR b ^ (n+1))) / (∏ n ∈ s, (1 - nomeR (5*b) ^ (n+1)))
  rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  have he (y : ℝ) (n : ℕ) : nomeR (5*y) ^ (n+1) = (nomeR y ^ (n+1))^5 := by
    unfold nomeR
    simp only [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp_rw [he]
  have hp : 0 ≤ nomeR a := (Real.exp_pos _).le
  apply Finset.prod_le_prod
  · intro n _
    have ht := pow_lt_one₀ hp (nome_lt ha) (Nat.succ_ne_zero n)
    exact div_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr
      (pow_lt_one₀ (pow_nonneg hp _) ht (show (5 : ℕ) ≠ 0 by decide)).le)
  · intro n _
    have hbp : 0 ≤ nomeR b := (Real.exp_pos _).le
    apply factor_mono (pow_nonneg hbp _) _ (pow_lt_one₀ hp (nome_lt ha) (Nat.succ_ne_zero n))
    exact pow_le_pow_left₀ hbp (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hab (by positivity)))) _

private theorem scaled_eq {y : ℝ} (hy : 0 < y) :
    Real.exp (-2 * Real.pi * y) * axisU y =
      (prodR y / prodR (5*y) * (prodR (2*y) / prodR (5*(2*y))))^2 := by
  have ev (m : ℝ) (hm : 0 < m) :
      ModularForm.eta ((m : ℂ) * ((y : ℂ) * I)) =
      ((Real.exp (-(2 * Real.pi * (m*y)) / 24) * prodR (m*y) : ℝ) : ℂ) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, etaR (mul_pos hm hy)]
  unfold axisU sunU
  rw [mul_comm I, u_formula, etaR hy]
  have e2 := ev 2 (by norm_num)
  have e5 := ev 5 (by norm_num)
  have e10 := ev 10 (by norm_num)
  norm_num only [Complex.ofReal_ofNat] at e2 e5 e10
  rw [e2,e5,e10, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_pow, Complex.ofReal_re, show 5*(2*y) = 10*y by ring]
  have hex : Real.exp (-2 * Real.pi * y) *
      (Real.exp (-(2 * Real.pi * y) / 24) * Real.exp (-(2 * Real.pi * (2*y)) / 24))^2 =
      (Real.exp (-(2 * Real.pi * (5*y)) / 24) * Real.exp (-(2 * Real.pi * (10*y)) / 24))^2 := by
    simp only [sq, ← Real.exp_add]
    congr 1
    ring
  have h5 := prod_pos (show 0 < 5*y by positivity)
  have h10 := prod_pos (show 0 < 10*y by positivity)
  rw [← div_eq_of_eq_mul (show
    (Real.exp (-(2 * Real.pi * y) / 24) * Real.exp (-(2 * Real.pi * (2*y)) / 24))^2 ≠ 0
    by positivity) hex.symm]
  field_simp

theorem axisU_scaled_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.exp (-2 * Real.pi * a) * axisU a ≤ Real.exp (-2 * Real.pi * b) * axisU b := by
  have hb := ha.trans_le hab
  rw [scaled_eq ha, scaled_eq hb]
  have hp {y : ℝ} (hy : 0 < y) : 0 ≤ prodR y / prodR (5*y) :=
    (div_pos (prod_pos hy) (prod_pos (by positivity))).le
  exact pow_le_pow_left₀ (mul_nonneg (hp ha) (hp (by positivity)))
    (mul_le_mul (ratio_mono ha hab) (ratio_mono (by positivity) (by linarith))
      (hp (by positivity)) (hp hb)) _

end
end Q494.Modular
