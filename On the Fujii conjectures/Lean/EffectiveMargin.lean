import FiniteReversal

open Real
namespace FujiiPaper
noncomputable section

private theorem linear_exp_tail {d x y : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : x ≤ y) :
    y*exp (-y/d) ≤ x*exp (-x/d) := by
  have h := add_one_le_exp ((y-x)/d)
  have hs : y ≤ x*exp ((y-x)/d) := by
    have h₁ := mul_le_mul_of_nonneg_left h (hd.le.trans hx)
    have h₂ := mul_le_mul_of_nonneg_right hx (div_nonneg (sub_nonneg.mpr hy) hd.le)
    rw [show d*((y-x)/d) = y-x by field_simp] at h₂
    linarith
  apply (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans_eq
  rw [mul_assoc,← exp_add,show (y-x)/d + -y/d = -x/d by ring]

private theorem quadratic_exp_tail {d x y : ℝ} (hd : 0 < d) (hx : 2*d ≤ x) (hy : x ≤ y) :
    y^2*exp (-y/d) ≤ x^2*exp (-x/d) := by
  have h := linear_exp_tail (d := 2*d) (by linarith) hx hy
  have sq' (t : ℝ) : (t*exp (-t/(2*d)))^2 = t^2*exp (-t/d) := by
    rw [mul_pow,pow_two (exp _),← exp_add,show -t/(2*d) + -t/(2*d) = -t/d by ring]
  rw [← sq',← sq']
  exact pow_le_pow_left₀ (mul_nonneg (by linarith) (exp_pos _).le) h _

private theorem exp_neg_upper {v c : ℝ} (hv : 0 ≤ v)
    (hc : (FiniteReversal.taylor (v/16) 12)^16 ≤ c) : exp (-v) ≤ c := by
  have h := FiniteReversal.exp_le_even_taylor 6 (div_nonneg hv (by norm_num : (0:ℝ) ≤ 16))
  have p := pow_le_pow_left₀ (exp_pos _).le h 16
  rw [← exp_nat_mul] at p
  norm_num only [Nat.cast_ofNat] at p
  rw [show 16 * -(v/16) = -v by ring] at p
  exact p.trans hc

private theorem exp_neg_lower {v c : ℝ} (hv : 0 ≤ v)
    (hpos : 0 ≤ FiniteReversal.taylor (v/16) 11)
    (hc : c ≤ (FiniteReversal.taylor (v/16) 11)^16) : c ≤ exp (-v) := by
  have h := FiniteReversal.odd_taylor_le_exp 5 (div_nonneg hv (by norm_num : (0:ℝ) ≤ 16))
  have p := pow_le_pow_left₀ hpos h 16
  rw [← exp_nat_mul] at p
  norm_num only [Nat.cast_ofNat] at p
  rw [show 16 * -(v/16) = -v by ring] at p
  exact hc.trans p

private theorem margin_interval {x y z b c e : ℝ} (hx : 12 ≤ x) (hy : x ≤ y) (hz : y ≤ z)
    (hb : exp (-(x/6)) ≤ b) (hc : c ≤ exp (-(z/2))) (he : exp (-x) ≤ e)
    (hr : 2/45*x^2*b - 2*z^2*c + 100*x*e < 0.683) :
    2/45*y^2*exp (-y/6) - 2*y^2*exp (-y/2) + 100*y*exp (-y) < 0.683 := by
  have h₁ := quadratic_exp_tail (d := 6) (by norm_num) (by linarith : 2*6 ≤ x) hy
  have h₂ := quadratic_exp_tail (d := 2) (by norm_num) (by linarith : 2*2 ≤ y) hz
  have h₃ := linear_exp_tail (d := 1) (by norm_num) (by linarith : 1 ≤ x) hy
  simp only [div_one] at h₃
  simp only [neg_div] at h₁ h₂ ⊢
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg x),mul_le_mul_of_nonneg_left hc (sq_nonneg z),
    mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ x)]

local macro "exp_hi" : tactic =>
  `(tactic| apply exp_neg_upper (by norm_num) <;> norm_num [FiniteReversal.taylor,Nat.factorial])

local macro "exp_lo" : tactic =>
  `(tactic| apply exp_neg_lower (by norm_num) <;> norm_num [FiniteReversal.taylor,Nat.factorial])

private theorem log_million_floor : (13.8:ℝ) ≤ log 1000000 := by
    have small : (1/10:ℝ) ≤ exp (-(2.3:ℝ)) := by exp_lo
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at small
    have e : exp (2.3:ℝ) ≤ 10 := by linarith
    have p := pow_le_pow_left₀ (exp_pos _).le e 6
    rw [← exp_nat_mul] at p
    norm_num at p
    apply (le_log_iff_exp_le (by norm_num)).mpr
    norm_num
    exact p

/-- The explicit elementary remainder in the large-scale endpoint bound. -/
theorem effective_endpoint_remainder {y : ℝ} (hy : log 1000000 ≤ y) :
    2/45*y^2*exp (-y/6) - 2*y^2*exp (-y/2) + 100*y*exp (-y) < 0.683 := by
  have floor := log_million_floor.trans hy
  by_cases h16 : y ≤ 16
  · exact margin_interval (x := 13.8) (z := 16) (b := 0.100258844) (c := 0.000335462)
      (e := 0.000001016) (by norm_num) (by linarith) h16 (by exp_hi) (by exp_lo) (by exp_hi) (by norm_num)
  by_cases h17 : y ≤ 17
  · exact margin_interval (x := 16) (z := 17) (b := 0.069483452) (c := 0.000203468)
      (e := 0.000000113) (by norm_num) (by linarith) h17 (by exp_hi) (by exp_lo) (by exp_hi) (by norm_num)
  by_cases h18 : y ≤ 18
  · exact margin_interval (x := 17) (z := 18) (b := 0.058816472) (c := 0.000123409)
      (e := 0.000000042) (by norm_num) (by linarith) h18 (by exp_hi) (by exp_lo) (by exp_hi) (by norm_num)
  by_cases h20 : y ≤ 20
  · exact margin_interval (x := 18) (z := 20) (b := 0.049787069) (c := 0.000045399)
      (e := 0.000000016) (by norm_num) (by linarith) h20 (by exp_hi) (by exp_lo) (by exp_hi) (by norm_num)
  have h₁ := quadratic_exp_tail (d := 6) (x := 20) (by norm_num) (by norm_num) (by linarith : 20 ≤ y)
  have h₂ := linear_exp_tail (d := 1) (x := 20) (by norm_num) (by norm_num) (by linarith : 20 ≤ y)
  have h₃ : exp (-(20/6:ℝ)) ≤ 0.035674 := by exp_hi
  have h₄ : exp (-(20:ℝ)) ≤ 0.000000003 := by exp_hi
  simp only [neg_div,div_one] at h₁ h₂ ⊢
  nlinarith [mul_nonneg (sq_nonneg y) (exp_pos (-(y/2))).le]

/-- A nonpositive leading term and the manuscript's explicit error budget
give the required strict endpoint margin in normalized coordinates. -/
theorem effective_endpoint_margin {y lead score : ℝ} (hy : log 1000000 ≤ y) (h : lead ≤ 0)
    (hs : score ≤ y*lead + 0.44 - 1.940 +
      (2/45*y^2*exp (-y/6) - 2*y^2*exp (-y/2) + 100*y*exp (-y))) :
    score < -0.8 := by
  have yp : 0 ≤ y := (log_nonneg (by norm_num)).trans hy
  linarith [effective_endpoint_remainder hy,mul_nonpos_of_nonneg_of_nonpos yp h]

/-- The sum of the two explicit errors from truncating the square-count
tangent estimate on the exponential probability space. -/
theorem square_truncation_budget {a y : ℝ} (ha : 10 ≤ a) (hy : log 1000000 ≤ y) :
    (y+2+(2+8/y)*(y/32+1/20))*exp (-((2*a+1)*y/32)) +
      (y+2)*(1+exp (a*y/16))*exp (-exp (a*y/16)) < 0.003 := by
  have h := log_million_floor.trans hy
  have yp : 0 < y := by linarith
  have hcoef : 8/y ≤ 1 := (div_le_iff₀ yp).mpr (by linarith)
  have hl : y+2+(2+8/y)*(y/32+1/20) ≤ 1.3*y := by
    have := mul_le_mul_of_nonneg_right (show 2+8/y ≤ 3 by linarith)
      (show 0 ≤ y/32+1/20 by positivity)
    linarith
  have hdec : exp (-((2*a+1)*y/32)) ≤ exp (-y/(32/21)) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) yp.le]
  have hsmall := linear_exp_tail (d := 32/21) (by norm_num) (by norm_num) h
  have hn : exp (-(13.8/(32/21):ℝ)) ≤ 0.000117 := by exp_hi
  have hleft : (y+2+(2+8/y)*(y/32+1/20))*exp (-((2*a+1)*y/32)) ≤
      1.3*(13.8*0.000117) := calc
    _ ≤ (1.3*y)*exp (-y/(32/21)) := mul_le_mul hl hdec (exp_pos _).le (by positivity)
    _ ≤ _ := by rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by norm_num); exact hsmall.trans (by simpa only [neg_div] using mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 13.8))
  let u := exp (a*y/16)
  have hu : y ≤ u := by
    have h₁ : 1+5*y/16 ≤ exp (a*y/32) := by
      have := add_one_le_exp (a*y/32)
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) yp.le]
    have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+5*y/16) h₁ 2
    rw [pow_two (exp _),← exp_add,show a*y/32+a*y/32=a*y/16 by ring] at h₂
    dsimp [u]; nlinarith [sq_nonneg (5*y/16-1)]
  have hlin := linear_exp_tail (d := 1) (by norm_num) (by linarith : 1 ≤ y) hu
  simp only [div_one] at hlin
  have hexp : exp (-u) ≤ exp (-y) := exp_le_exp.mpr (neg_le_neg hu)
  have hquad := quadratic_exp_tail (d := 1) (by norm_num) (by norm_num) h
  simp only [div_one] at hquad
  have hbase : exp (-(13.8:ℝ)) ≤ 0.000001016 := by exp_hi
  have hright : (y+2)*(1+u)*exp (-u) ≤ 2*(13.8^2*0.000001016) := calc
    _ ≤ (y+2)*((1+y)*exp (-y)) := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hexp,hlin]
    _ ≤ 2*(y^2*exp (-y)) := by
      rw [← mul_assoc,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      nlinarith [mul_nonneg (show 0 ≤ y-4 by linarith) yp.le]
    _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (by norm_num); exact hquad.trans (mul_le_mul_of_nonneg_left hbase (by norm_num))
  change _ + (y+2)*(1+u)*exp (-u) < _
  linarith only [hleft,hright]


/-- Dusart's pointwise square-count bound after the two tangent inequalities.
The threshold 599 holds throughout the middle integration interval. -/
theorem square_count_tangent {y t : ℝ} (hy : log 1000000 ≤ y) (ht : 0 < t)
    (hcut : |log t| ≤ y/32) :
    599 ≤ exp (y/2)*t ∧
    y+2-(2+8/y)*log t ≤
      y^2/2*(1/log (exp (y/2)*t) + 1/(log (exp (y/2)*t))^2) := by
  have h := log_million_floor.trans hy
  have yp : 0 < y := by linarith
  obtain ⟨hl,_⟩ := abs_le.mp hcut
  have he : exp (-(15*13.8/32:ℝ)) ≤ 1/599 := by exp_hi
  rw [exp_neg,inv_eq_one_div] at he
  have h599 : 599 ≤ exp (15*13.8/32:ℝ) := by
    have := (div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<599)).mp he
    linarith
  constructor
  · rw [← exp_log ht,← exp_add]
    exact h599.trans (exp_le_exp.mpr (by linarith))
  rw [Real.log_mul (exp_pos _).ne' ht.ne',log_exp]
  let z := 2*log t/y
  have hz : -1 < z := by dsimp [z]; apply (lt_div_iff₀ yp).mpr; linarith
  have hz' : 0 < 1+z := by linarith
  have h₁ : 1-z ≤ 1/(1+z) := by
    apply (le_div_iff₀ hz').mpr
    nlinarith [sq_nonneg z]
  have h₂ : 1-2*z ≤ 1/(1+z)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hz')).mpr
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 3+2*z by linarith)]
  have hd : y/2 + log t = y/2*(1+z) := by dsimp [z]; field_simp <;> ring
  rw [hd]
  calc
    _ = y*(1-z)+2*(1-2*z) := by dsimp [z]; field_simp <;> ring
    _ ≤ y*(1/(1+z))+2*(1/(1+z)^2) := by linarith [mul_le_mul_of_nonneg_left h₁ yp.le]
    _ = _ := by field_simp <;> ring


end
end FujiiPaper
