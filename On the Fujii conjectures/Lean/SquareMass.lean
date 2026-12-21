import SquareTails
import CountingRace

open Real Set MeasureTheory Filter
namespace FujiiPaper

private theorem square_scaled_summable {a : ℝ} (ap : 0 < a) (y : ℝ) : Summable (fun p : Nat.Primes => exp (-((p.val/exp (y/2))^(2*a)))) := by
    have h := (summable_exp_neg_mul_nat_rpow (show 0 < 2*a by positivity)
      (inv_pos.mpr (rpow_pos_of_pos (exp_pos (y/2)) (2*a)))).subtype {p : ℕ | p.Prime}
    apply h.congr
    intro p; dsimp only [Function.comp_apply]
    rw [div_rpow (Nat.cast_nonneg _) (exp_pos _).le]; simp only [div_eq_inv_mul]

private theorem square_scaled_weight (p : Nat.Primes) (a y : ℝ) :
    exp (-((p.val/exp (y/2))^(2*a))) = exp (-(((p.val:ℝ)^2*exp (-y))^a)) := by
  have h₁ : exp (y/2)^2 = exp y := by rw [sq,← exp_add]; congr 1; ring
  rw [rpow_mul (div_nonneg (Nat.cast_nonneg _) (exp_pos _).le),rpow_ofNat,div_pow,h₁,div_eq_mul_inv,← exp_neg]

/-- All-prime square mass, in the normalization used by the effective formula. -/
theorem square_mass_lower_of_dusart {a y : ℝ} (ha : 10 ≤ a) (hy : log 1000000 ≤ y)
    (hπ : ∀ x : ℝ, 599 ≤ x → x/log x + x/(log x)^2 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)) :
    (y+2)*Gamma (1+1/(2*a))-0.003 <
      y^2/(2*exp (y/2))*(∑' p : Nat.Primes, exp (-(((p.val:ℝ)^2*exp (-y))^a))) := by
  have ap : 0 < a := by linarith
  have yp : 0 < y := (log_pos (by norm_num : (1:ℝ)<1000000)).trans_le hy
  let v := 1/(2*a)
  let C := y^2/(2*exp (y/2))
  let count := fun t : ℝ => (Nat.primeCounting ⌊exp (y/2)*t^v⌋₊ : ℝ)*exp (-t)
  let middle := Ioc (exp (-(a*y/16))) (exp (a*y/16))
  have hsub : middle ⊆ Ioi 0 := fun t ht => (exp_pos _).trans ht.1
  have hs := square_scaled_summable ap y
  have he : (∑' p : Nat.Primes, exp (-((p.val/exp (y/2))^(2*a)))) =
      ∫ t in Ioi 0, count t := by
    simpa only [count,v,one_div,Nat.primeCounting,Nat.primeCounting'] using
      exponential_count_integral Nat.Prime (fun _ hp => hp.pos) (show 0 < 2*a by positivity) (exp_pos (y/2))
  have hi : IntegrableOn count (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [← he]; exact (hs.tsum_pos (fun _ => (exp_pos _).le) ⟨2,Nat.prime_two⟩ (exp_pos _)).ne'
  have hmid := square_middle_tangent_lower ha hy
  have ht : IntegrableOn (squareTangentIntegrand v y) middle :=
    IntegrableOn.mono_set (((square_gamma_integrable (by dsimp [v]; positivity : 0<v)).1.const_mul (y+2)).sub
      ((square_gamma_integrable (by dsimp [v]; positivity : 0<v)).2.const_mul (2+8/y))) hsub
  have hcmp : (∫ t in middle, squareTangentIntegrand v y t) ≤ ∫ t in middle, C*count t := by
    apply integral_mono_ae ht (IntegrableOn.mono_set (hi.const_mul C) hsub)
    filter_upwards [ae_restrict_mem (show MeasurableSet middle from measurableSet_Ioc)] with t ht'
    simpa only [count,C,v,mul_assoc,mul_left_comm,mul_comm] using square_tangent_le_count ha hy ht' hπ
  have hmono : (∫ t in middle, C*count t) ≤ ∫ t in Ioi 0, C*count t := by
    apply setIntegral_mono_set (hi.const_mul C) _ (Eventually.of_forall hsub)
    exact Eventually.of_forall (fun t => by dsimp [C,count]; positivity)
  have h := hmid.trans_le (hcmp.trans hmono)
  rw [integral_const_mul,← he] at h
  apply h.trans_eq
  congr 1
  apply tsum_congr
  intro p
  exact square_scaled_weight p a y

/-- Effective lower bound for the contribution of odd prime squares. -/
theorem odd_square_lower_of_dusart {a y : ℝ} (ha : 10 ≤ a) (hy : log 1000000 ≤ y)
    (hπ : ∀ x : ℝ, 599 ≤ x → x/log x + x/(log x)^2 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)) :
    exp (y/2)/y^2*((y+2)*Gamma (1+1/(2*a))-0.003)-1/2 <
      (∑' p : Nat.Primes, if p.val = 2 then 0 else exp (-(((p.val:ℝ)^2*exp (-y))^a)))/2 := by
  let w := fun p : Nat.Primes => exp (-(((p.val:ℝ)^2*exp (-y))^a))
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  have hs : Summable w := (square_scaled_summable (by linarith : 0<a) y).congr
    (fun p => square_scaled_weight p a y)
  have he := hs.tsum_eq_add_tsum_ite two
  have heq (p : Nat.Primes) : p = two ↔ p.val = 2 := Subtype.ext_iff
  simp_rw [heq] at he
  have hw : w two ≤ 1 := exp_le_one_iff.mpr (by apply neg_nonpos.mpr; positivity)
  have hy' : 0 < y := (log_pos (by norm_num : (1:ℝ)<1000000)).trans_le hy
  have h := square_mass_lower_of_dusart ha hy hπ
  change _ < y^2/(2*exp (y/2))*(∑' p, w p) at h
  rw [he] at h
  change _ < (∑' p : Nat.Primes, if p.val = 2 then 0 else w p)/2
  have h' := mul_lt_mul_of_pos_left h (show 0 < exp (y/2)/y^2 by positivity)
  rw [← mul_assoc,show exp (y/2)/y^2*(y^2/(2*exp (y/2)))=1/2 by field_simp] at h'
  linarith

end FujiiPaper
