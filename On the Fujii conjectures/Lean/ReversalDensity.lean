import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

namespace FujiiPaper.FiniteReversal
noncomputable section

def jumpCorrection (u : ℝ) : ℝ :=
  (1/(5*(1-Real.exp (-u))) - Real.exp (-2*u)/(1-Real.exp (-5*u))) / u

private def v (u : ℝ) := (1-Real.exp (-u))/(1+Real.exp (-u))

private theorem v_bounds {u : ℝ} (hu : 0 < u) : 0 < v u ∧ v u < 1 := by
  have h : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold v
  constructor
  · exact div_pos (by linarith) (by positivity)
  · rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-u)]

private theorem v_derivative (u : ℝ) :
    HasDerivAt v ((1-v u^2)/2) u := by
  have he := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
  convert ((hasDerivAt_const u (1:ℝ)).sub he).div ((hasDerivAt_const u (1:ℝ)).add he)
    (show (1:ℝ)+Real.exp (-u) ≠ 0 by positivity) using 1
  simp [v, Function.comp_def]
  field_simp
  ring

private theorem from_zero {f d : ℝ → ℝ} (h : ∀ u, HasDerivAt f (d u) u)
    (hpos : ∀ u > 0, 0 ≤ d u) {u : ℝ} (hu : 0 ≤ u) : f 0 ≤ f u := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).differentiableAt.differentiableWithinAt) _ Set.left_mem_Ici hu hu
  intro x hx
  rw [(h x).deriv]
  exact hpos x (by simpa using hx)

private theorem v_time_bounds {u : ℝ} (hu : 0 < u) :
    v u * (1 + v u^2/3) ≤ u/2 ∧ u/2*(1-v u^2) ≤ v u := by
  constructor
  · have hd (x : ℝ) : HasDerivAt (fun y => y/2 - v y - v y^3/3) (v x^4/2) x := by
      convert (((hasDerivAt_id x).div_const 2).sub (v_derivative x)).sub
        (((v_derivative x).pow 3).div_const 3) using 1 <;> dsimp <;> ring
    have h := from_zero hd (fun x _ => by positivity) hu.le
    simp only [v, neg_zero, Real.exp_zero] at h ⊢
    norm_num at h
    linarith only [h]
  · have hd (x : ℝ) : HasDerivAt (fun y => v y - y/2*(1-v y^2))
        (x/2*v x*(1-v x^2)) x := by
      convert (v_derivative x).sub (((hasDerivAt_id x).div_const 2).mul
        ((hasDerivAt_const x (1:ℝ)).sub ((v_derivative x).pow 2))) using 1 <;> dsimp <;> ring
    have h := from_zero hd (fun x hx => by
      obtain ⟨hp, hl⟩ := v_bounds hx
      exact mul_nonneg (by positivity) (by nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < 1+v x by linarith)])) hu.le
    simpa [v] using h

private theorem correction_identity {u : ℝ} (hu : 0 < u) :
    jumpCorrection u * (5*u*(5+10*v u^2+v u^4)) =
      2*v u*(5-v u^2)*(1+v u) := by
  have he (k : ℕ) : Real.exp (-(k:ℝ)*u) = Real.exp (-u)^k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h5 : Real.exp (-u)^5 < 1 := by
    rw [← he]; apply Real.exp_lt_one_iff.mpr; push_cast; linarith
  unfold jumpCorrection v
  rw [show Real.exp (-2*u) = _ from he 2, show Real.exp (-5*u) = _ from he 5]
  have H := sub_pos.mpr h1
  have J := sub_pos.mpr h5
  field_simp (disch := positivity) [hu.ne', (sub_pos.mpr h1).ne', (sub_pos.mpr h5).ne',
    (show 1+Real.exp (-u) ≠ 0 by positivity)]
  <;> ring

theorem jumpCorrection_bounds {u : ℝ} (hu : 0 < u) :
    0 < jumpCorrection u ∧ jumpCorrection u ≤ 7/32 ∧
    (u ≤ 1/2 → 1/5 ≤ jumpCorrection u) := by
  have h := correction_identity hu
  obtain ⟨hp, hl⟩ := v_bounds hu
  obtain ⟨ht, hs⟩ := v_time_bounds hu
  have hsq : v u^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < 1+v u by linarith)]
  have hden : 0 < 5*u*(5+10*v u^2+v u^4) := by positivity
  constructor
  · exact pos_of_mul_pos_left (h.symm ▸ (show 0 < 2*v u*(5-v u^2)*(1+v u) by
      have : 0 < 5-v u^2 := by linarith
      positivity)) hden.le
  constructor
  · apply (mul_le_mul_iff_left₀ hden).mp
    rw [h]
    have hmul := mul_le_mul_of_nonneg_right ht (show 0 ≤ 5+10*v u^2+v u^4 by positivity)
    have hquad : 0 ≤ 45-480*v u+1321*v u^2 := by
      nlinarith [sq_nonneg (1321*v u-240)]
    nlinarith [mul_nonneg hp.le hquad, mul_nonneg hp.le (show 0 ≤ v u^3 by positivity),
      show 0 ≤ v u^5 by positivity, show 0 ≤ v u^7 by positivity]
  · intro hsmall
    have hv : v u ≤ 1/4 := by nlinarith [show 0 ≤ v u^3 by positivity]
    have hpoly : 0 ≤ 5-16*v u-6*v u^2+v u^4 := by
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hv), sq_nonneg (v u^2)]
    have hmul := mul_le_mul_of_nonneg_right hs (show 0 ≤ 5+10*v u^2+v u^4 by positivity)
    apply (mul_le_mul_iff_left₀ hden).mp
    rw [h]
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr hsq)).mp
    nlinarith [mul_nonneg hp.le hpoly]

open Set MeasureTheory

private theorem measurable_jumpCorrection : Measurable jumpCorrection := by
  unfold jumpCorrection
  fun_prop

/-- Index k represents the (k+1)-fold convolution on the positive half-line. -/
def correctionPower : ℕ → ℝ → ℝ
  | 0 => jumpCorrection
  | k+1 => fun u => ∫ x in Ioc 0 u, correctionPower k x * jumpCorrection (u-x)

theorem correctionPower_measurable (k : ℕ) : Measurable (correctionPower k) := by
  induction k with
  | zero => exact measurable_jumpCorrection
  | succ k ih =>
    let f : ℝ × ℝ → ℝ := fun p => if 0 < p.2 ∧ p.2 ≤ p.1 then
      correctionPower k p.2 * jumpCorrection (p.1-p.2) else 0
    have hf : Measurable f := by
      apply Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
      · exact (ih.comp measurable_snd).mul (measurable_jumpCorrection.comp
          (measurable_fst.sub measurable_snd))
      · exact measurable_const
    have h := (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    convert h using 1
    funext u
    change (∫ x in Ioc 0 u, correctionPower k x * jumpCorrection (u-x)) = _
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ioc 0 u <;> simp [f, Set.indicator, Set.mem_Ioc] at hx ⊢ <;> simp [hx]

private theorem jump_bound_zero {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ jumpCorrection u ∧ jumpCorrection u ≤ 7/32 := by
  rcases hu.eq_or_lt with h | h
  · subst u; norm_num [jumpCorrection]
  · exact ⟨(jumpCorrection_bounds h).1.le, (jumpCorrection_bounds h).2.1⟩

theorem correctionPower_bound (k : ℕ) {u : ℝ} (hu : 0 < u) :
    0 ≤ correctionPower k u ∧
    correctionPower k u ≤ ((7/32:ℝ)^(k+1) / k.factorial) * u^k := by
  induction k generalizing u with
  | zero => simpa [correctionPower] using jump_bound_zero hu.le
  | succ k ih =>
    let C : ℝ := (7/32:ℝ)^(k+2) / k.factorial
    have hpoint {x : ℝ} (hx : x ∈ Ioc 0 u) :
        0 ≤ correctionPower k x * jumpCorrection (u-x) ∧
        correctionPower k x * jumpCorrection (u-x) ≤ C*x^k := by
      obtain ⟨hp, hb⟩ := ih hx.1
      obtain ⟨hq, hc⟩ := jump_bound_zero (sub_nonneg.mpr hx.2)
      refine ⟨mul_nonneg hp hq, (mul_le_mul hb hc hq (hp.trans hb)).trans_eq ?_⟩
      dsimp [C]; rw [show k+2=k+1+1 by omega, pow_succ (7/32:ℝ) (k+1)]; ring
    have hi : IntegrableOn (fun x : ℝ => C*x^k) (Ioc 0 u) :=
      (continuous_const.mul (continuous_id.pow k)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hj : IntegrableOn (fun x => correctionPower k x * jumpCorrection (u-x)) (Ioc 0 u) := by
      apply hi.mono' (((correctionPower_measurable k).mul (measurable_jumpCorrection.comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      change ‖correctionPower k x * jumpCorrection (u-x)‖ ≤ _
      rw [Real.norm_of_nonneg (hpoint hx).1]
      exact (hpoint hx).2
    constructor
    · exact setIntegral_nonneg measurableSet_Ioc (fun x hx => (hpoint hx).1)
    · apply (setIntegral_mono_on hj hi measurableSet_Ioc (fun x hx => (hpoint hx).2)).trans_eq
      rw [← intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_const_mul, integral_pow]
      simp [C, Nat.factorial_succ, div_eq_mul_inv, mul_inv_rev]; ring

theorem correctionSeries_bound {u : ℝ} (hu : 0 < u) :
    Summable (fun k : ℕ => correctionPower k u / (k+1).factorial) ∧
    jumpCorrection u ≤ ∑' k : ℕ, correctionPower k u / (k+1).factorial ∧
    (∑' k : ℕ, correctionPower k u / (k+1).factorial) ≤ (7/32)*Real.exp (7*u/64) := by
  have hf (k : ℕ) : (2:ℝ)^k ≤ ((k+1).factorial:ℝ) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.factorial_succ (k+1), Nat.cast_mul, pow_succ]
      calc
        _ ≤ ((k+1).factorial:ℝ)*2 := by gcongr
        _ ≤ _ := by rw [mul_comm]; gcongr; exact_mod_cast (by omega : 2 ≤ k+1+1)
  have he : HasSum (fun k : ℕ => (7*u/64)^k / k.factorial) (Real.exp (7*u/64)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (7*u/64)
  have major := he.mul_left (7/32:ℝ)
  have hb (k : ℕ) : correctionPower k u / (k+1).factorial ≤
      7/32 * ((7*u/64)^k / k.factorial) := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply (correctionPower_bound k hu).2.trans
    calc
      _ = 7/32*((7*u/64)^k/k.factorial)*2^k := by
        rw [show 7*u/64=(7/32:ℝ)*u/2 by ring, div_pow ((7/32:ℝ)*u) 2,
          mul_pow (7/32:ℝ) u, pow_succ (7/32:ℝ)]
        field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf k) (by positivity)
  have hn (k : ℕ) : 0 ≤ correctionPower k u / (k+1).factorial :=
    div_nonneg (correctionPower_bound k hu).1 (by positivity)
  have hs := Summable.of_nonneg_of_le hn hb major.summable
  refine ⟨hs, ?_, (hs.tsum_le_tsum hb major.summable).trans_eq major.tsum_eq⟩
  simpa [correctionPower] using hs.le_tsum 0 (fun k _ => hn k)

end
end FujiiPaper.FiniteReversal
