import SquareMass
import EffectivePowerPairs
import MillionScaleRace

open Real
namespace FujiiPaper

/-- Removing all prime powers from an effective order-one explicit formula.
The two arithmetic inputs are stated in the normalization in which they enter. -/
theorem effective_race_margin_of_prime_power_bound (kernel : MellinFamily) {a y V : ℝ}
    (ha : 10 ≤ a) (hy : log 1000000 ≤ y)
    (hπ : ∀ x : ℝ, 599 ≤ x → x/log x + x/(log x)^2 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ))
    (hlead : V ≤ Gamma (1+1/(2*a)))
    (hformula : y^2/exp (y/2)*(∑' n : ℕ, weightedMangoldtTerm kernel a 1 y n).re ≤
      y*V+0.44+100*y*exp (-y)) :
    y^2/exp (y/2)*race kernel a 1 (exp y) < -0.8 := by
  have ap : 0 < a := by linarith
  have yp : 0 < y := (log_pos (by norm_num : (1:ℝ)<1000000)).trans_le hy
  let C := y^2/exp (y/2)
  let m := Gamma (1+1/(2*a))
  let w := fun p : Nat.Primes => if p.val = 2 then (0:ℝ) else exp (-(((p.val:ℝ)^2*exp (-y))^a))
  let H := (∑' q : Nat.Primes × ℕ, weightedMangoldtTerm kernel a 1 y (q.1.val^(q.2+3))).re
  have seq (p : Nat.Primes) :
      (if p.val = 2 then (0:ℂ) else (kernel.K a 1 ((p.val:ℝ)^2*exp (-y)):ℂ)/2) =
        ((w p/2 : ℝ):ℂ) := by
    dsimp only [w]; split_ifs
    · simp
    rw [first_order_kernel_eq kernel ap (show 0 < (p.val:ℝ)^2*exp (-y) by
      have := (show (0:ℝ)<p.val by exact_mod_cast p.property.pos); positivity)]
    push_cast; rfl
  rw [weightedMangoldt_split kernel ap one_pos y,← race_exp_eq_character kernel ap one_pos y] at hformula
  simp_rw [seq] at hformula
  rw [← Complex.ofReal_tsum,tsum_div_const,Complex.add_re,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_re] at hformula
  change C*(race kernel a 1 (exp y)+(∑' p, w p)/2+H) ≤ _ at hformula
  have hC : 0 < C := by dsimp [C]; positivity
  have hs := mul_lt_mul_of_pos_left (odd_square_lower_of_dusart ha hy hπ) hC
  change C*(exp (y/2)/y^2*((y+2)*m-0.003)-1/2) < C*((∑' p, w p)/2) at hs
  have hcancel : C*(exp (y/2)/y^2) = 1 := by dsimp [C]; field_simp
  rw [mul_sub,← mul_assoc,hcancel,one_mul] at hs
  have hh := mul_lt_mul_of_pos_left (higher_power_tail_effective_lower kernel ha hy) hC
  change C*((9.69-(2*exp (y/3)/15+2))/3) < C*H at hh
  have hc : C*exp (y/3) = y^2*exp (-y/6) := by
    dsimp [C]; rw [div_eq_mul_inv,← exp_neg,mul_assoc,← exp_add]; congr 2; ring
  have he : C = y^2*exp (-y/2) := by dsimp [C]; rw [div_eq_mul_inv,← exp_neg,neg_div]
  have hm : 0.9715 < m := (square_gamma_bounds (v := 1/(2*a)) (by positivity)
    ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))).1
  apply effective_endpoint_margin (lead := V-m) hy (by linarith)
  change C*race kernel a 1 (exp y) ≤ _
  nlinarith only [hs,hh,hformula,hc,he,hm,hC]

/-- A uniform bound on the smoothed prime-power sum implies both parts of
the first-order endpoint statement, including every finite scale. -/
theorem endpoint_sign_and_limit_of_prime_power_bound (kernel : MellinFamily) {a : ℝ}
    (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hπ : ∀ x : ℝ, 599 ≤ x → x/log x + x/(log x)^2 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ))
    (hformula : ∀ y ≥ log 1000000, y^2/exp (y/2)*
      (∑' n : ℕ, weightedMangoldtTerm kernel a 1 y n).re ≤
      y*Gamma (1+1/(2*a))+0.44+100*y*exp (-y)) :
    (∀ X > 0, race kernel a 1 X < 0) ∧ Filter.Tendsto (race kernel a 1) Filter.atTop Filter.atBot := by
  have bound {X : ℝ} (hx : 1000000 ≤ X) :
      race kernel a 1 X < -(0.8:ℝ)*(sqrt X/(log X)^2) := by
    have xp : 0 < X := by linarith
    have yl : log 1000000 ≤ log X := log_le_log (by norm_num) hx
    have yp : 0 < log X := log_pos (by linarith)
    have h := effective_race_margin_of_prime_power_bound kernel ha yl hπ le_rfl (hformula _ yl)
    rw [exp_log xp] at h
    have hs : sqrt X = exp (log X/2) := by
      rw [sqrt_eq_rpow,rpow_def_of_pos xp]; congr 1; ring
    rw [hs]
    have h' := mul_lt_mul_of_pos_left h (show 0 < exp (log X/2)/(log X)^2 by positivity)
    rw [← mul_assoc,show exp (log X/2)/(log X)^2*((log X)^2/exp (log X/2))=1 by field_simp,
      one_mul] at h'
    linarith
  constructor
  · intro X hp
    rcases le_total X 1000000 with hx|hx
    · exact first_order_negative_to_million kernel ha ha' hp hx
    · exact (bound hx).trans_le (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  · apply endpoint_divergence
    filter_upwards [Filter.eventually_ge_atTop (1000000:ℝ)] with X hx
    exact (bound hx).le

end FujiiPaper
