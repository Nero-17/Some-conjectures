import SquareGamma
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real Set MeasureTheory Filter
open scoped Topology
namespace FujiiPaper

noncomputable def squareTangentIntegrand (v y t : ℝ) : ℝ :=
  (y+2)*(exp (-t)*t^v) - (2+8/y)*(exp (-t)*t^v*log (t^v))

private theorem tangent_integrable {v : ℝ} (hv : 0 < v) (y : ℝ) :
    IntegrableOn (squareTangentIntegrand v y) (Ioi 0) :=
  ((square_gamma_integrable hv).1.const_mul _).sub ((square_gamma_integrable hv).2.const_mul _)

private theorem exp_first_tail {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ in Ioi b, t*exp (-t)) = (1+b)*exp (-b) := by
  have hd (x : ℝ) (_ : x ∈ Ici b) :
      HasDerivAt (fun t : ℝ => -(1+t)*exp (-t)) (x*exp (-x)) x := by
    convert (((hasDerivAt_id x).const_add 1).neg.mul (hasDerivAt_id x).neg.exp) using 1 <;> simp [Pi.neg_apply,id_eq] <;> ring
  have hlim : Tendsto (fun t : ℝ => -(1+t)*exp (-t)) atTop (𝓝 0) := by
    have h₀ := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have h₁ := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa only [pow_zero,one_mul,pow_one,neg_mul,add_mul,neg_add_rev,add_zero,neg_zero] using (h₀.add h₁).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x hx => mul_nonneg (hb.trans hx).le (exp_pos _).le) hlim
  simpa only [zero_sub,neg_mul,neg_neg] using h

theorem square_upper_tail {v y b : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (hy : 0 < y) (hb : 1 ≤ b) :
    (∫ t in Ioi b, squareTangentIntegrand v y t) ≤ (y+2)*(1+b)*exp (-b) := by
  have hb' : 0 < b := by linarith
  have hsub : Ioi b ⊆ Ioi 0 := Ioi_subset_Ioi hb'.le
  have hi : IntegrableOn (fun t : ℝ => t*exp (-t)) (Ioi b) := by
    have h := GammaIntegral_convergent (by norm_num : (0:ℝ)<2)
    simpa only [show (2:ℝ)-1=1 by norm_num,rpow_one,mul_comm] using h.mono_set hsub
  calc
    _ ≤ ∫ t : ℝ in Ioi b, (y+2)*(t*exp (-t)) := by
      apply integral_mono_ae ((tangent_integrable hv y).mono_set hsub) (hi.const_mul _)
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := b))] with t ht
      have ht' : 1 ≤ t := hb.trans (le_of_lt ht)
      have hs := rpow_le_rpow_of_exponent_le ht' hv'
      rw [rpow_one] at hs
      have hp := one_le_rpow ht' hv.le
      unfold squareTangentIntegrand
      have hl := log_nonneg hp
      calc
        _ ≤ (y+2)*(exp (-t)*t^v) := sub_le_self _ (mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (exp_pos _).le (zero_le_one.trans hp)) hl))
        _ ≤ (y+2)*(exp (-t)*t) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hs (exp_pos _).le) (by linarith)
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul,exp_first_tail hb']; ring

/-- On the lower tail freeze the power at its endpoint and integrate
the remaining affine function of the logarithm exactly. -/
theorem square_lower_tail {v y b : ℝ} (hv : 0 < v) (hy : 0 < y) (hb : 0 < b) (hb' : b ≤ 1) :
    (∫ t in Ioc 0 b, squareTangentIntegrand v y t) ≤
      b^v*b*(y+2+(2+8/y)*v*(1-log b)) := by
  let c := (2+8/y)*v
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hlog : IntegrableOn log (Ioc 0 b) := intervalIntegral.intervalIntegrable_log'.1
  have hone : IntegrableOn (fun _ : ℝ => y+2) (Ioc 0 b) := by
    exact integrableOn_const (measure_Ioc_lt_top.ne)
  have hi := (hone.sub (hlog.const_mul c)).const_mul (b^v)
  calc
    _ ≤ ∫ t : ℝ in Ioc 0 b, b^v*((y+2)-c*log t) := by
      apply integral_mono_ae ((tangent_integrable hv y).mono_set Ioc_subset_Ioi_self) hi
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := b))] with t ht
      have hp := rpow_le_rpow ht.1.le ht.2 hv.le
      have h1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith [ht.1])
      have hpos : 0 ≤ y+2-c*log t := by
        have := mul_nonpos_of_nonneg_of_nonpos hc (log_nonpos ht.1.le (ht.2.trans hb')); linarith
      unfold squareTangentIntegrand
      rw [log_rpow ht.1]
      calc
        _ = (exp (-t)*t^v)*(y+2-c*log t) := by dsimp [c]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right h1 (rpow_nonneg ht.1.le _)).trans (by simpa using hp)) hpos
    _ = _ := by
      rw [integral_const_mul,integral_sub hone (hlog.const_mul c),integral_const_mul,setIntegral_const,
        Real.volume_real_Ioc_of_le hb.le, sub_zero,← intervalIntegral.integral_of_le hb.le,integral_log_from_zero]
      simp only [smul_eq_mul]
      dsimp [c]; ring

theorem integral_split_positive_tail {f : ℝ → ℝ} {u w : ℝ} (h : u ≤ w) (hi : IntegrableOn f (Ioi u)) :
    (∫ t in Ioi u, f t) = (∫ t in Ioc u w, f t) + ∫ t in Ioi w, f t := by
  have hu : Ioc u w ∪ Ioi w = Ioi u := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h,_⟩|h'); exact h; exact h.trans_lt h'
    · intro ht
      by_cases hw : t ≤ w
      · exact Or.inl ⟨ht,hw⟩
      · exact Or.inr (lt_of_not_ge hw)
  calc
    _ = ∫ t in Ioc u w ∪ Ioi w, f t := by rw [hu]
    _ = _ := setIntegral_union (s := Ioc u w) (t := Ioi w)
      (Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂))
      measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi h))

/-- The retained middle integral itself has the square-tangent main term,
with an absolute loss strictly smaller than 0.003. -/
theorem square_middle_tangent_lower {a y : ℝ} (ha : 10 ≤ a) (hy : log 1000000 ≤ y) :
    (y+2)*Gamma (1+1/(2*a))-0.003 <
      ∫ t in Ioc (exp (-(a*y/16))) (exp (a*y/16)), squareTangentIntegrand (1/(2*a)) y t := by
  have ap : 0 < a := by linarith
  have yp : 0 < y := (log_pos (by norm_num : (1:ℝ)<1000000)).trans_le hy
  let v := 1/(2*a)
  let l := exp (-(a*y/16))
  let u := exp (a*y/16)
  have vp : 0 < v := by dsimp [v]; positivity
  have vsmall : v ≤ 1/20 := by dsimp [v]; apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; linarith
  have lp : 0 < l := exp_pos _
  have ll : l ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_pos ap yp])
  have uu : 1 ≤ u := one_le_exp (by positivity)
  have hi := tangent_integrable vp y
  have hs := integral_split_positive_tail lp.le hi
  have hs' := integral_split_positive_tail (ll.trans uu) (hi.mono_set (Ioi_subset_Ioi lp.le))
  have hfull := square_full_tangent_lower vp vsmall yp
  change (y+2)*Gamma (1+v) < ∫ t in Ioi 0, squareTangentIntegrand v y t at hfull
  rw [hs,hs'] at hfull
  have lower := square_lower_tail vp yp lp ll
  have upper := square_upper_tail vp (vsmall.trans (by norm_num)) yp uu
  have heq : l^v*l = exp (-((2*a+1)*y/32)) := by
    dsimp [l,v]; rw [← exp_mul,← exp_add]; congr 1; field_simp; ring
  have hc : v*(1-log l) = v+y/32 := by
    dsimp [v,l]; rw [log_exp]; field_simp; ring
  rw [heq, mul_assoc (2+8/y) v, hc] at lower
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show v+y/32 ≤ y/32+1/20 by linarith)
      (show 0 ≤ 2+8/y by positivity)) (exp_pos (-((2*a+1)*y/32))).le
  have budget := square_truncation_budget ha hy
  change _ + (y+2)*(1+u)*exp (-u) < _ at budget
  change (y+2)*Gamma (1+v)-0.003 < ∫ t in Ioc l u, squareTangentIntegrand v y t
  linarith only [hfull,lower,upper,hl,budget]

/-- At each retained value of the exponential variable, the tangent
integrand is below the normalized prime count under Dusart's explicit bound. -/
theorem square_tangent_le_count {a y t : ℝ} (ha : 10 ≤ a) (hy : log 1000000 ≤ y)
    (ht : t ∈ Ioc (exp (-(a*y/16))) (exp (a*y/16)))
    (hπ : ∀ x : ℝ, 599 ≤ x →
      x/log x + x/(log x)^2 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)) :
    squareTangentIntegrand (1/(2*a)) y t ≤ y^2/(2*exp (y/2))*exp (-t)*
      (Nat.primeCounting ⌊exp (y/2)*t^(1/(2*a))⌋₊ : ℝ) := by
  have ap : 0 < a := by linarith
  have tp : 0 < t := (exp_pos _).trans ht.1
  let v := 1/(2*a)
  let T := t^v
  let x := exp (y/2)*T
  have vp : 0 < v := by dsimp [v]; positivity
  have Tp : 0 < T := rpow_pos_of_pos tp v
  have hcut : |log T| ≤ y/32 := by
    have l := log_le_log (exp_pos _) ht.1.le
    have u := log_le_log tp ht.2
    rw [log_exp] at l u
    rw [show log T = v*log t from log_rpow tp _]
    have eq : v*(a*y/16) = y/32 := by dsimp [v]; field_simp; ring
    exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left l vp.le],
      (mul_le_mul_of_nonneg_left u vp.le).trans_eq eq⟩
  obtain ⟨hx,hs⟩ := square_count_tangent hy Tp hcut
  have h₁ := mul_le_mul_of_nonneg_left hs (mul_nonneg (exp_pos (-t)).le Tp.le)
  have h₂ := mul_le_mul_of_nonneg_left (hπ x hx)
    (show 0 ≤ y^2/(2*exp (y/2))*exp (-t) by positivity)
  change squareTangentIntegrand v y t ≤ _
  unfold squareTangentIntegrand
  calc
    _ = (exp (-t)*T)*(y+2-(2+8/y)*log T) := by dsimp [T]; ring
    _ ≤ _ := h₁
    _ = y^2/(2*exp (y/2))*exp (-t)*(x/log x+x/(log x)^2) := by
      change _ * (y^2/2*(1/log x + 1/(log x)^2)) = _
      dsimp only [x]; field_simp <;> ring
    _ ≤ _ := h₂

end FujiiPaper
