import PrimeRaceFormula
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Filter Set Complex MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

/-- Every value of an absolutely convergent exponential sum recurs along
integer translates. The frequencies may satisfy arbitrary integral relations. -/
theorem phase_sum_recurrence {ι : Type*} (γ : ι → ℝ) (c : ι → ℂ)
    (hc : Summable (fun i => ‖c i‖)) (u : ℝ) :
    let S := fun y : ℝ => ∑' i, c i * Complex.exp (Complex.I * (γ i*y:ℝ))
    MapClusterPt (S u) atTop (fun n : ℕ => S (u+n)) := by
  intro S
  let x := fun i => Circle.exp (γ i)
  let F := fun z : ι → Circle => ∑' i, c i * ((Circle.exp (γ i*u):Circle):ℂ) * (z i:ℂ)
  have hF : Continuous F := by
    apply continuous_tsum (u := fun i => ‖c i‖)
    · intro i
      exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
    · exact hc
    · intro i z
      simp only [norm_mul,Circle.norm_coe,mul_one,le_rfl]
  have h0 : F 1 = S u := by
    apply tsum_congr
    intro i
    simp [Circle.coe_exp,mul_comm]
  have hpow (n : ℕ) : F (x^n) = S (u+n) := by
    apply tsum_congr
    intro i
    change c i * ((Circle.exp (γ i*u):Circle):ℂ) * ((Circle.exp (γ i)^n:Circle):ℂ) = _
    rw [← Circle.exp_natCast_mul, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp]
    congr 2
    push_cast
    ring
  have h := (mapClusterPt_one_atTop_pow x).continuousAt_comp hF.continuousAt
  simpa only [Function.comp_def,h0,hpow] using h

/-- The leading term of the normalized race, including the negative
square-prime bias. -/
def betaRaceProfile (kernel : MellinFamily) (a r y : ℝ) : ℝ :=
  let M := mellin (fun t => (kernel.K a r t:ℂ))
  Neg.neg (M (1/2)/2 + ∑' ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0},
    ((betaMultiplicity ρ.val:ℂ) * M ρ.val) * Complex.exp (Complex.I * (ρ.val.im*y:ℝ))).re

theorem beta_profile_coefficients_summable (kernel : MellinFamily) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    let M := mellin (fun t => (kernel.K a r t:ℂ))
    Summable (fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} =>
      ‖(betaMultiplicity ρ.val:ℂ)*M ρ.val‖) := by
  let M := mellin (fun t => (kernel.K a r t:ℂ))
  obtain ⟨g,hg,h⟩ := mellin_derivatives_zero_majorant_box kernel ha le_rfl (r₁ := r) hr
  let c := fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} => (betaMultiplicity ρ.val:ℂ)*M ρ.val
  have hc : Summable (fun ρ => ‖c ρ‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
    intro ρ
    have hb := h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ ρ 0 (by simp)
    simp only [Complex.ofReal_zero,sub_zero] at hb
    dsimp only [c]
    rw [norm_mul,Complex.norm_natCast]
    apply le_trans _ hb
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [norm_nonneg (deriv M ρ.val),norm_nonneg (deriv (deriv M) ρ.val)]
  exact hc

theorem betaRaceProfile_recurrence (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) (u : ℝ) : MapClusterPt (betaRaceProfile kernel a r u) atTop
      (fun n : ℕ => betaRaceProfile kernel a r (u+n)) := by
  let M := mellin (fun t => (kernel.K a r t:ℂ))
  let c := fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} => (betaMultiplicity ρ.val:ℂ)*M ρ.val
  have hc : Summable (fun ρ => ‖c ρ‖) := beta_profile_coefficients_summable kernel ha hr
  have recur := phase_sum_recurrence (fun ρ => ρ.val.im) c hc u
  exact recur.continuousAt_comp (f := fun w : ℂ => -(M (1/2)/2+w).re) (by fun_prop)

/-- The actual race approaches its recurrent leading profile after
normalization. The derivative phase sum is uniformly bounded in time. -/
theorem normalized_race_sub_profile_tendsto (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Tendsto (fun y : ℝ => y/Real.exp (y/2)*race kernel a r (Real.exp y) -
      betaRaceProfile kernel a r y) atTop (𝓝 0) := by
  let M := mellin (fun t => (kernel.K a r t:ℂ))
  obtain ⟨C,Y,hC,hY,h⟩ := normalized_prime_race_two_terms_box kernel hRH ha le_rfl (r₁ := r) hr
  obtain ⟨g,hg,hbox⟩ := mellin_derivatives_zero_majorant_box kernel ha le_rfl (r₁ := r) hr
  let D := ‖deriv M (1/2)/2‖ + ∑' ρ, g ρ
  refine squeeze_zero_norm' (show ∀ᶠ y : ℝ in atTop,
    ‖y/Real.exp (y/2)*race kernel a r (Real.exp y)-betaRaceProfile kernel a r y‖ ≤ C*(1/y)^2+D*(1/y) from ?_) ?_
  · filter_upwards [eventually_ge_atTop Y] with y hy
    have hp : 0 < y := by linarith
    let phase := fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} =>
      (betaMultiplicity ρ.val:ℂ)*Complex.exp (Complex.I*(ρ.val.im*y:ℝ))
    let A := M (1/2)/2 + ∑' ρ, phase ρ * M ρ.val
    let B := deriv M (1/2)/2 + ∑' ρ, phase ρ * deriv M ρ.val
    obtain ⟨_,hs,he⟩ := h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ y hy
    have hD : ‖B‖ ≤ D := by
      apply (norm_add_le ..).trans
      apply add_le_add_right
      apply (norm_tsum_le_tsum_norm hs.norm).trans
      apply hs.norm.tsum_le_tsum _ hg
      intro ρ
      have hb := hbox a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ ρ 0 (by simp)
      simp only [Complex.ofReal_zero,sub_zero] at hb
      change ‖phase ρ*deriv M ρ.val‖ ≤ _
      rw [norm_mul,show ‖phase ρ‖ = (betaMultiplicity ρ.val:ℝ) by
        simp [phase,Complex.norm_exp,Complex.mul_re]]
      apply le_trans _ hb
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith [norm_nonneg (M ρ.val),norm_nonneg (deriv (deriv M) ρ.val)]
    have hA : betaRaceProfile kernel a r y = -A.re := by
      dsimp only [A,betaRaceProfile,phase,M]
      congr 3
      apply tsum_congr
      intro ρ
      ring
    let q := y/Real.exp (y/2)
    let R : ℂ := (q:ℂ)*(race kernel a r (Real.exp y):ℂ) + A
    have he' : ‖R-B/y‖ ≤ C/y^2 := he
    have hre : R.re = q*race kernel a r (Real.exp y) + A.re := by simp [R,Complex.mul_re]
    rw [hA,sub_neg_eq_add,Real.norm_eq_abs,← hre]
    apply (Complex.abs_re_le_norm R).trans
    calc
      _ ≤ ‖R-B/y‖ + ‖B/y‖ := by simpa only [sub_add_cancel] using norm_add_le (R-B/y) (B/y)
      _ ≤ C/y^2+D/y := add_le_add he' (by
        rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
        exact div_le_div_of_nonneg_right hD hp.le)
      _ = _ := by ring
  · have h₀ : Tendsto (fun y : ℝ => 1/y) atTop (𝓝 0) := by simpa [one_div] using tendsto_inv_atTop_zero
    simpa using ((h₀.pow 2).const_mul C).add (h₀.const_mul D)


/-- A strict sign witnessed by the leading profile forces excursions of
arbitrary size with that sign in the original prime race. -/
theorem race_excursions_of_profile_sign (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (u s : ℝ)
    (hs : 0 < s * betaRaceProfile kernel a r u) (B : ℝ) :
    ∃ᶠ X in atTop, B < s * race kernel a r X := by
  let P := betaRaceProfile kernel a r
  let y := fun n : ℕ => u + (n:ℝ)
  have hy : Tendsto y atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hX : Tendsto (fun n => Real.exp (y n)) atTop atTop := Real.tendsto_exp_atTop.comp hy
  let d := s * P u / 3
  have hd : 0 < d := by dsimp [d,P]; linarith
  have hc := betaRaceProfile_recurrence kernel ha hr u
  have hrec : ∃ᶠ n : ℕ in atTop, 2*d < s * P (y n) := by
    apply hc.frequently (p := fun w => 2*d < s*w)
    apply (continuousAt_const.mul continuousAt_id).eventually_const_lt
    dsimp [d,P]
    linarith
  have err := ((normalized_race_sub_profile_tendsto kernel hRH ha hr).comp hy).const_mul s
  have he : ∀ᶠ n : ℕ in atTop, -d < s*(y n/Real.exp (y n/2)*race kernel a r (Real.exp (y n))-P (y n)) := by
    apply err.eventually_const_lt
    simp [hd]
  have grow : Tendsto (fun t : ℝ => Real.exp (t/2)/t) atTop atTop := by
    simpa [Real.rpow_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_exp_mul_div_rpow_atTop 1 (1/2) (by norm_num))
  have hlarge := ((tendsto_const_mul_atTop_of_pos hd).2 (grow.comp hy)).eventually (eventually_gt_atTop B)
  apply Filter.Frequently.filter_mono (f := Filter.map (fun n => Real.exp (y n)) atTop) _ hX
  apply Filter.frequently_map.mpr
  apply (hrec.and_eventually (((he.and hlarge).and (hy.eventually (eventually_gt_atTop (0:ℝ)))))).mono
  rintro n ⟨h₁,⟨⟨h₂,h₃⟩,hn⟩⟩
  have hq : d < y n/Real.exp (y n/2) * (s*race kernel a r (Real.exp (y n))) := by
    linarith only [h₁,h₂]
  have hh := mul_lt_mul_of_pos_left hq (div_pos (Real.exp_pos (y n/2)) hn)
  change B < d*(Real.exp (y n/2)/y n) at h₃
  apply h₃.trans
  convert hh using 1 <;> field_simp <;> ring


theorem race_oscillates_of_profile_signs (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r u v : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hpos : 0 < betaRaceProfile kernel a r u) (hneg : betaRaceProfile kernel a r v < 0) :
    Oscillates (race kernel a r) := by
  constructor
  · intro B
    simpa using race_excursions_of_profile_sign kernel hRH ha hr u 1 (by simpa using hpos) B
  · intro B
    have h := race_excursions_of_profile_sign kernel hRH ha hr v (-1) (by simpa using hneg) (-B)
    simpa using h

/-- A uniform strict negative margin of the leading profile implies divergence
to minus infinity for all sufficiently large real scales. -/
theorem race_tendsto_atBot_of_profile_margin (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 0 < d)
    (hneg : ∀ y : ℝ, betaRaceProfile kernel a r y ≤ -d) :
    Tendsto (race kernel a r) atTop atBot := by
  have he := (normalized_race_sub_profile_tendsto kernel hRH ha hr).eventually_lt_const
    (show (0:ℝ) < d/2 by positivity)
  have grow : Tendsto (fun t : ℝ => Real.exp (t/2)/t) atTop atTop := by
    simpa [Real.rpow_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_exp_mul_div_rpow_atTop 1 (1/2) (by norm_num))
  have hlog : Tendsto (fun y => race kernel a r (Real.exp y)) atTop atBot := by
    have hup : Tendsto (fun y : ℝ => (-d/2)*(Real.exp (y/2)/y)) atTop atBot :=
      (tendsto_const_mul_atBot_iff_neg grow).2 (by linarith)
    refine tendsto_atBot_mono' _ ?_ hup
    · filter_upwards [he,eventually_gt_atTop (0:ℝ)] with y herr hy
      have hb : y/Real.exp (y/2)*race kernel a r (Real.exp y) ≤ -d/2 := by
        change y/Real.exp (y/2)*race kernel a r (Real.exp y)-betaRaceProfile kernel a r y < d/2 at herr
        linarith [hneg y]
      have hh := mul_le_mul_of_nonneg_right hb (div_pos (Real.exp_pos (y/2)) hy).le
      convert hh using 1 <;> field_simp <;> ring
  apply (hlog.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  simp [Function.comp_def,Real.exp_log hX]


/-- A trigonometric polynomial without a constant frequency has a
nonnegative real value. Averaging over a half-period eliminates one frequency
at a time, including when the frequencies have rational relations. -/
theorem finite_phase_sum_nonnegative {ι : Type*} (γ : ι → ℝ) (S : Finset ι)
    (hn : ∀ i ∈ S, γ i ≠ 0) (c : ι → ℂ) :
    ∃ y : ℝ, 0 ≤ (∑ i ∈ S, c i * Complex.exp (Complex.I*(γ i*y:ℝ))).re := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => exact ⟨0, by simp⟩
  | @insert j S hj ih =>
    let t := Real.pi / γ j
    let e := fun i (y : ℝ) => Complex.exp (Complex.I*(γ i*y:ℝ))
    have he (i : ι) (y : ℝ) : e i (y+t) = e i y * e i t := by
      dsimp [e]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hj' : γ j ≠ 0 := hn j (Finset.mem_insert_self ..)
    have hejt : e j t = -1 := by
      dsimp [e,t]
      rw [show γ j * (Real.pi/γ j) = Real.pi by field_simp, mul_comm]
      exact Complex.exp_pi_mul_I
    let c' := fun i => c i*(1+e i t)
    obtain ⟨y,hy⟩ := ih (fun i hi => hn i (Finset.mem_insert_of_mem hi)) c'
    let P := fun v : ℝ => ∑ i ∈ insert j S, c i * e i v
    have heq : P y + P (y+t) = ∑ i ∈ S, c' i * e i y := by
      dsimp only [P]
      rw [Finset.sum_insert hj,Finset.sum_insert hj,he j,hejt]
      calc
        _ = ∑ i ∈ S, (c i * e i y + c i * e i (y+t)) := by rw [Finset.sum_add_distrib]; ring
        _ = _ := Finset.sum_congr rfl (fun i _ => by rw [he]; dsimp [c']; ring)
    have hp : 0 ≤ (P y).re + (P (y+t)).re := by
      rw [← Complex.add_re,heq]
      exact hy
    by_cases h : 0 ≤ (P y).re
    · exact ⟨y,h⟩
    · exact ⟨y+t,by change 0 ≤ (P (y+t)).re; linarith⟩


theorem phase_sum_re_above_neg {ι : Type*} (γ : ι → ℝ) (c : ι → ℂ)
    (hn : ∀ i, γ i ≠ 0) (hc : Summable (fun i => ‖c i‖)) {d : ℝ} (hd : 0 < d) :
    ∃ y : ℝ, -d < (∑' i, c i * Complex.exp (Complex.I*(γ i*y:ℝ))).re := by
  classical
  obtain ⟨S,hS⟩ := ((tendsto_tsum_compl_atTop_zero (fun i => ‖c i‖)).eventually_lt_const hd).exists
  obtain ⟨y,hy⟩ := finite_phase_sum_nonnegative γ S (fun i _ => hn i) c
  refine ⟨y,?_⟩
  let f := fun i => c i * Complex.exp (Complex.I*(γ i*y:ℝ))
  have hf (i : ι) : ‖f i‖ = ‖c i‖ := by simp [f,Complex.norm_exp,Complex.mul_re]
  have hs : Summable f := hc.of_norm_bounded fun i => (hf i).le
  rw [← hs.sum_add_tsum_subtype_compl S, Complex.add_re]
  have hb := norm_tsum_le_tsum_norm ((hs.subtype (· ∉ S)).norm)
  change ‖∑' i : {i // i ∉ S}, f i‖ ≤ ∑' i : {i // i ∉ S}, ‖f i‖ at hb
  simp only [hf] at hb
  have ht := (abs_le.mp (Complex.abs_re_le_norm (∑' i : {i // i ∉ S}, f i))).1
  change -d < (∑ i ∈ S, f i).re + (∑' i : {i // i ∉ S}, f i).re
  change 0 ≤ (∑ i ∈ S, f i).re at hy
  linarith

/-- The positive square bias forces a negative leading-profile value for
every positive exponent and order. -/
theorem betaRaceProfile_exists_negative (kernel : MellinFamily) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) : ∃ y : ℝ, betaRaceProfile kernel a r y < 0 := by
  let M := mellin (fun t => (kernel.K a r t:ℂ))
  have hpos : 0 < (M (1/2)/2).re := by
    obtain ⟨F,_,hf,hM⟩ := kernel_mellin_analytic kernel ha hr
    have h := (hM ((1/2:ℝ):ℂ) (by norm_num)).symm.trans (hf (1/2) (by norm_num))
    change 0 < (mellin (fun t => (kernel.K a r t:ℂ)) (1/2)/2).re
    push_cast at h
    rw [h]
    simp only [Complex.div_ofNat_re,Complex.ofReal_re]
    positivity [Real.Gamma_pos_of_pos (div_pos (by norm_num : (0:ℝ) < 1/2) ha)]
  let c := fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} => (betaMultiplicity ρ.val:ℂ)*M ρ.val
  have hc : Summable (fun ρ => ‖c ρ‖) := beta_profile_coefficients_summable kernel ha hr
  obtain ⟨y,hy⟩ := phase_sum_re_above_neg (fun ρ => ρ.val.im) c
    (fun ρ => dirichletBeta_zero_im_ne_zero ρ.property.2 (by rw [ρ.property.1]; norm_num)) hc hpos
  refine ⟨y,?_⟩
  change -(M (1/2)/2 + ∑' ρ, c ρ * Complex.exp (Complex.I*(ρ.val.im*y:ℝ))).re < 0
  rw [Complex.add_re]
  linarith

theorem race_arbitrarily_negative (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (B : ℝ) :
    ∃ᶠ X in atTop, race kernel a r X < B := by
  obtain ⟨v,hv⟩ := betaRaceProfile_exists_negative kernel ha hr
  simpa using race_excursions_of_profile_sign kernel hRH ha hr v (-1) (by simpa using hv) (-B)


theorem race_oscillates_of_positive_profile (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r u : ℝ} (ha : 0 < a) (hr : 0 < r) (hpos : 0 < betaRaceProfile kernel a r u) :
    Oscillates (race kernel a r) := by
  obtain ⟨v,hv⟩ := betaRaceProfile_exists_negative kernel ha hr
  exact race_oscillates_of_profile_signs kernel hRH ha hr hpos hv


end
end FujiiPaper
