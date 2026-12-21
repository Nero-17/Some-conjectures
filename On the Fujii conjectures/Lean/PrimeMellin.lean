import GammaDilation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

open Set MeasureTheory Filter
open scoped Topology
namespace FujiiPaper
noncomputable section

private abbrev PrimeIn (r : ℕ) := {p : ℕ // p.Prime ∧ p % 4 = r}

/-- The prime Dirichlet series of a single residue class, on the initial
half-plane of absolute convergence. -/
def primeClassDirichlet (r : ℕ) (s : ℂ) : ℂ :=
  ∑' p : PrimeIn r, (1/(p.val:ℂ))^s

private def exponentialClass (r : ℕ) (t : ℝ) : ℝ :=
  ∑' p : PrimeIn r, Real.exp (-((p.val:ℝ)*t))

private theorem class_mellin (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1) * (exponentialClass r t : ℂ)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (t:ℂ)^(s-1) * (exponentialClass r t : ℂ)) =
      primeClassDirichlet r s * Complex.Gamma s := by
  let f := fun (p : PrimeIn r) (t : ℝ) => (t:ℂ)^(s-1) * (Real.exp (-((p.val:ℝ)*t)):ℂ)
  let μ := volume.restrict (Ioi (0:ℝ))
  have hp (p : PrimeIn r) : 0 < (p.val:ℝ) := by exact_mod_cast p.property.1.pos
  have hs' : 0 < s.re := by linarith
  have he (p : PrimeIn r) : (∫ t, f p t ∂μ) = (1/(p.val:ℂ))^s * Complex.Gamma s := by
    simpa [f, μ, Complex.ofReal_exp] using Complex.integral_cpow_mul_exp_neg_mul_Ioi hs' (hp p)
  have hnorm (p : PrimeIn r) : (∫ t, ‖f p t‖ ∂μ) = (p.val:ℝ)^(-s.re) * Real.Gamma s.re := by
    calc
      _ = ∫ t in Ioi (0:ℝ), t^(s.re-1) * Real.exp (-((p.val:ℝ)*t)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change ‖(t:ℂ)^(s-1) * (Real.exp (-((p.val:ℝ)*t)):ℂ)‖ = _
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < t from ht),
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rfl
      _ = _ := by
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs' (hp p), one_div,
          Real.inv_rpow (hp p).le, Real.rpow_neg (hp p).le]
  have hsum := ((Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)).subtype
    {p : ℕ | p.Prime ∧ p % 4 = r}).mul_right (Real.Gamma s.re)
  have hm : Measurable (Function.uncurry f) := by
    have hprime : Measurable (fun p : PrimeIn r => (p.val:ℝ)) := measurable_of_countable _
    dsimp [Function.uncurry, f]
    fun_prop
  have hi (p : PrimeIn r) : Integrable (f p) μ := by
    apply (integrable_norm_iff (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mp
    exact Integrable.of_integral_ne_zero ((hnorm p).trans_ne
      (mul_pos (Real.rpow_pos_of_pos (hp p) _) (Real.Gamma_pos_of_pos hs')).ne')
  have hsumNorm : Summable (fun p : PrimeIn r => ∫ t, ‖f p t‖ ∂μ) :=
    hsum.congr (fun p => (hnorm p).symm)
  have hprod : Integrable (Function.uncurry f) (Measure.count.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨.of_forall hi, integrable_count_iff.mpr ?_⟩
    simpa only [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] using hsumNorm
  have ht (t : ℝ) (ht : 0 < t) : Summable (fun p : PrimeIn r => Real.exp (-((p.val:ℝ)*t))) := by
    simpa [div_eq_mul_inv] using exponential_class_summable r (a := 1) zero_lt_one (inv_pos.mpr ht)
  have hpoint : (fun t => ∫ p, f p t ∂Measure.count) =ᵐ[μ]
      (fun t : ℝ => (t:ℂ)^(s-1) * (exponentialClass r t : ℂ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht'
    have hc := (Complex.ofRealCLM.hasSum (ht t ht').hasSum).summable
    have hsumt := hc.mul_left ((t:ℂ)^(s-1))
    have hfi : Integrable (fun p => f p t) Measure.count := integrable_count_iff.mpr hsumt.norm
    rw [integral_countable' hfi]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    exact ((Complex.ofRealCLM.hasSum (ht t ht').hasSum).mul_left ((t:ℂ)^(s-1))).tsum_eq
  refine ⟨hprod.integral_prod_right.congr hpoint, ?_⟩
  rw [← integral_congr_ae hpoint, ← integral_integral_swap (f := f) hprod]
  have hfi : Integrable (fun p => ∫ t, f p t ∂μ) Measure.count := hprod.integral_prod_left
  rw [integral_countable' hfi]
  simp [he, primeClassDirichlet, tsum_mul_right]

private theorem exponential_race_at_reciprocal (kernel : MellinFamily) {t : ℝ} (ht : 0 < t) :
    race kernel 1 1 (1/t) = exponentialClass 1 t - exponentialClass 3 t := by
  have hc (r : ℕ) : (∑' p : PrimeIn r, kernel.K 1 1 ((p.val:ℝ)/(1/t))) = exponentialClass r t := by
    apply tsum_congr
    intro p
    rw [unit_kernel_eq_exponential kernel
      (show 0 < (p.val:ℝ)/(1/t) from div_pos (by exact_mod_cast p.property.1.pos) (one_div_pos.mpr ht))]
    simp
  exact congrArg₂ (fun x y : ℝ => x-y) (hc 1) (hc 3)

/-- The Mellin transform of the actual first-order Fujii race, with the sign
fixed by its two prime classes and absolute integrability on Re(s)>1. -/
theorem exponential_race_mellin (kernel : MellinFamily) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1) * (race kernel 1 1 (1/t):ℂ)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (t:ℂ)^(s-1) * (race kernel 1 1 (1/t):ℂ)) =
      (primeClassDirichlet 1 s - primeClassDirichlet 3 s) * Complex.Gamma s := by
  have h₁ := class_mellin 1 hs
  have h₃ := class_mellin 3 hs
  have he : (fun t : ℝ => (t:ℂ)^(s-1) * (race kernel 1 1 (1/t):ℂ)) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => (t:ℂ)^(s-1) * (exponentialClass 1 t:ℂ) -
        (t:ℂ)^(s-1) * (exponentialClass 3 t:ℂ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [exponential_race_at_reciprocal kernel ht, Complex.ofReal_sub, mul_sub]
  refine ⟨(h₁.1.sub h₃.1).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub h₁.1 h₃.1, h₁.2, h₃.2, sub_mul]

/-- Identify the difference of the two series with the actual mod-four
character on primes, including the vanishing contribution at two. -/
theorem primeClassDirichlet_sub_eq_character {s : ℂ} (hs : 1 < s.re) :
    primeClassDirichlet 1 s - primeClassDirichlet 3 s =
      ∑' n : ℕ, if n.Prime then (ZMod.χ₄ (n : ZMod 4) : ℂ) * (1/(n:ℂ))^s else 0 := by
  let w := fun n : ℕ => (1/(n:ℂ))^s
  have hn (n : ℕ) : ‖w n‖ = (n:ℝ)^(-s.re) := by
    have h : (1/(n:ℂ)) = (((1/(n:ℝ)):ℝ):ℂ) := by push_cast; rfl
    dsimp only [w]
    rw [h, Complex.norm_cpow_eq_rpow_re_of_nonneg (by positivity) (by linarith : s.re ≠ 0),
      one_div, Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
  have hsum : Summable w := Summable.of_norm (by
    simpa only [hn] using (Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)))
  let A := fun r : ℕ => {n : ℕ | n.Prime ∧ n % 4 = r}
  change (∑' p : (A 1), w p.val) - (∑' p : (A 3), w p.val) = _
  rw [tsum_subtype (A 1) w, tsum_subtype (A 3) w, ← (hsum.indicator (A 1)).tsum_sub (hsum.indicator (A 3))]
  apply tsum_congr
  intro n
  by_cases hp : n.Prime
  · have hlt := Nat.mod_lt n (by decide : 0 < 4)
    rw [if_pos hp, ZMod.χ₄_nat_eq_if_mod_four]
    rcases (show n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega) with h | h | h | h <;>
      simp [A, Set.indicator, hp, h, show n%2 = (n%4)%2 by omega, w]
  · simp [A, Set.indicator, hp]

/-- Initial-half-plane identity in mathlib's Dirichlet-series normalization. -/
theorem exponential_race_mellin_LSeries (kernel : MellinFamily) {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Ioi (0:ℝ), (t:ℂ)^(s-1) * (race kernel 1 1 (1/t):ℂ)) =
      LSeries (fun n : ℕ => if n.Prime then (ZMod.χ₄ (n : ZMod 4) : ℂ) else 0) s *
        Complex.Gamma s := by
  rw [(exponential_race_mellin kernel hs).2, primeClassDirichlet_sub_eq_character hs]
  congr 1
  apply tsum_congr
  intro n
  by_cases hp : n.Prime
  · rw [LSeries.term_of_ne_zero hp.ne_zero]
    simp only [hp, if_true, one_div, div_eq_mul_inv, one_mul]
    rw [Complex.inv_cpow]
    have harg : Complex.arg (n:ℂ) = 0 := by
      simpa only [Complex.ofReal_natCast] using
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    rw [harg]
    exact Real.pi_ne_zero.symm
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, hp]

/-- The prime-power series entering the contour shift is the logarithmic
derivative of the same continued L-function used by BetaCriticalLine. -/
theorem beta_vonMangoldt_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun k : ℕ => (ZMod.χ₄ (k : ZMod 4) : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ)) s =
      -deriv (ZMod.LFunction (fun k : ZMod 4 => (ZMod.χ₄ k : ℂ))) s /
        ZMod.LFunction (fun k : ZMod 4 => (ZMod.χ₄ k : ℂ)) s := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have he : ZMod.LFunction (fun k : ZMod 4 => (ZMod.χ₄ k : ℂ)) =ᶠ[𝓝 s]
      LSeries (fun k : ℕ => χ k) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact ZMod.LFunction_eq_LSeries _ hz
  rw [he.deriv_eq, he.eq_of_nhds]
  exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs

/-- Exponentially smoothed prime powers for the true mod-four character. -/
def betaPrimePowerSum (t : ℝ) : ℂ :=
  ∑' k : ℕ, (ZMod.χ₄ (k : ZMod 4) : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ) *
    (Real.exp (-(k:ℝ)*t) : ℂ)

theorem betaPrimePowerSum_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin betaPrimePowerSum s = Complex.Gamma s *
      (-deriv (ZMod.LFunction (fun k : ZMod 4 => (ZMod.χ₄ k : ℂ))) s /
        ZMod.LFunction (fun k : ZMod 4 => (ZMod.χ₄ k : ℂ)) s) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let a := fun k : ℕ => χ k * (ArithmeticFunction.vonMangoldt k : ℂ)
  have hL : LSeriesSummable a s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have h0 : a 0 = 0 := by simp [a]
  have hnorm : Summable (fun k : ℕ => ‖a k‖/(k:ℝ)^s.re) := by
    apply hL.norm.congr
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [LSeries.term, h0]
    · rw [LSeries.norm_term_eq, if_neg hk]
  have hsum (t : ℝ) (ht : 0 < t) : Summable (fun k : ℕ => a k * (Real.exp (-(k:ℝ)*t):ℂ)) := by
    apply Summable.of_norm_bounded (g := fun k : ℕ => (k:ℝ)^1 * Real.exp (-t*k))
      (Real.summable_pow_mul_exp_neg_nat_mul 1 ht)
    intro k
    have hΛ : ArithmeticFunction.vonMangoldt k ≤ (k:ℝ) := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · exact ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    have hb : ‖a k‖ ≤ (k:ℝ) := by
      rw [show a k = χ k * (ArithmeticFunction.vonMangoldt k : ℂ) from rfl, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans hΛ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -(k:ℝ)*t = -t*k by ring, pow_one]
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  have hm := hasSum_mellin (a := a) (p := fun k : ℕ => (k:ℝ)) (F := betaPrimePowerSum)
    (fun k => by rcases eq_or_ne k 0 with rfl | hk; exact Or.inl h0; exact Or.inr (by positivity))
    (show 0 < s.re by linarith) (fun t ht => (hsum t ht).hasSum) hnorm
  rw [← beta_vonMangoldt_LSeries hs, ← hm.tsum_eq]
  change _ = Complex.Gamma s * ∑' k, LSeries.term a s k
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rcases eq_or_ne k 0 with rfl | hk
  · simp [h0]
  · rw [LSeries.term_of_ne_zero hk]
    push_cast
    ring

/-- Mellin multiplier for a dilated exponential weight at any real exponent.
The branch of the complex power is fixed by the positive dilation parameter. -/
theorem exponential_weight_mellin {a k : ℝ} (ha : 0 < a) (hk : 0 < k) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ => (Real.exp (-((k*t)^a)):ℂ)) s =
      (k:ℂ)^(-s) * (Complex.Gamma (s/a)/a) := by
  let e := fun t : ℝ => (Real.exp (-t):ℂ)
  have hs' : 0 < (s/(a:ℂ)).re := by rw [Complex.div_ofReal_re]; exact div_pos hs ha
  have he : mellin e (s/a) = Complex.Gamma (s/a) := by
    rw [Complex.Gamma_eq_integral hs']
    unfold mellin Complex.GammaIntegral
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp [e]; ring
  change mellin (fun t => (fun x : ℝ => e (x^a)) (k*t)) s = _
  rw [mellin_comp_mul_left (fun x : ℝ => e (x^a)) s hk, mellin_comp_rpow, he, abs_of_pos ha]
  simp [smul_eq_mul, Complex.real_smul, div_eq_mul_inv, mul_comm]

/-- On any line of absolute Dirichlet convergence a power-exponential
smoothing has the exact multiplier Gamma(s/a)/a. -/
theorem power_exponential_dirichlet_mellin (c : ℕ → ℂ) (h0 : c 0 = 0)
    {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) (hc : LSeriesSummable c s) :
    mellin (fun t : ℝ => ∑' k : ℕ, c k * (Real.exp (-(((k:ℝ)*t)^a)):ℂ)) s =
      LSeries c s * (Complex.Gamma (s/a)/a) := by
  let f := fun (k : ℕ) (t : ℝ) => (t:ℂ)^(s-1) * (c k * (Real.exp (-(((k:ℝ)*t)^a)):ℂ))
  let μ := volume.restrict (Ioi (0:ℝ))
  have hm (k : ℕ) : Measurable (f k) := by dsimp [f]; fun_prop
  have hnorm (k : ℕ) : (∫ t, ‖f k t‖ ∂μ) =
      ‖LSeries.term c s k‖ * (Real.Gamma (s.re/a)/a) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [f, h0]
    have hk' : 0 < (k:ℝ) := by positivity
    calc
      _ = ∫ t in Ioi (0:ℝ), ‖c k‖ * (Real.exp (-((t/(1/(k:ℝ)))^a)) * t^(s.re-1)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only [f]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < t from ht),
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        simp only [Complex.sub_re, Complex.one_re, div_div_eq_mul_div, div_one, mul_comm t (k:ℝ)]
        ring
      _ = _ := by
        rw [integral_const_mul, scaled_exponential_moment ha (one_div_pos.mpr hk') hs,
          LSeries.norm_term_eq, if_neg hk, one_div, Real.inv_rpow hk'.le]
        ring
  have hi (k : ℕ) : Integrable (f k) μ := by
    by_cases h : c k = 0
    · simp [f, h]
    have hk : k ≠ 0 := fun h' => h (h' ▸ h0)
    apply (integrable_norm_iff (hm k).aestronglyMeasurable).mp
    apply Integrable.of_integral_ne_zero
    rw [hnorm, LSeries.norm_term_eq, if_neg hk]
    positivity
  have hsum := hc.norm.mul_right (Real.Gamma (s.re/a)/a)
  have hswap := integral_tsum_of_summable_integral_norm hi
    (hsum.congr (fun k => (hnorm k).symm))
  have hterm (k : ℕ) : (∫ t, f k t ∂μ) = LSeries.term c s k * (Complex.Gamma (s/a)/a) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [f, h0]
    have hscale := exponential_weight_mellin ha (show 0 < (k:ℝ) by positivity) hs
    calc
      _ = c k * mellin (fun t : ℝ => (Real.exp (-(((k:ℝ)*t)^a)):ℂ)) s := by
        rw [mellin, ← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        dsimp [f]; ring
      _ = _ := by rw [hscale, LSeries.term_of_ne_zero hk, Complex.cpow_neg]; push_cast; ring
  rw [mellin]
  calc
    _ = ∫ t, ∑' k, f k t ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [f, smul_eq_mul, tsum_mul_left]
    _ = _ := by rw [← hswap]; simp only [hterm, tsum_mul_right, LSeries]

/-- The Dirichlet series on the initial contour with the auxiliary factor
k^(−u) used to remove the logarithmic prime weight in Section 2. -/
theorem shifted_beta_prime_powers_mellin {a u : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : 0 < s.re) (hline : 1 < (s+u).re) :
    mellin (fun t : ℝ => ∑' k : ℕ,
      ((ZMod.χ₄ (k : ZMod 4) : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ) *
        (k:ℂ)^(-(u:ℂ))) * (Real.exp (-(((k:ℝ)*t)^a)):ℂ)) s =
      (-deriv (ZMod.LFunction (fun k : ZMod 4 => (ZMod.χ₄ k : ℂ))) (s+u) /
        ZMod.LFunction (fun k : ZMod 4 => (ZMod.χ₄ k : ℂ)) (s+u)) * (Complex.Gamma (s/a)/a) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let c := fun k : ℕ => χ k * (ArithmeticFunction.vonMangoldt k : ℂ)
  have hterm (k : ℕ) : LSeries.term (fun j : ℕ => c j * (j:ℂ)^(-(u:ℂ))) s k =
      LSeries.term c (s+u) k := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    rw [LSeries.term_of_ne_zero hk, LSeries.term_of_ne_zero hk,
      Complex.cpow_neg, Complex.cpow_add _ _ hk']
    ring
  have hL : LSeriesSummable c (s+u) := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hline
  have eq := power_exponential_dirichlet_mellin (fun j : ℕ => c j * (j:ℂ)^(-(u:ℂ)))
    (by simp [c]) ha hs (hL.congr fun j => (hterm j).symm)
  refine eq.trans ?_
  rw [← beta_vonMangoldt_LSeries hline]
  exact congrArg (fun z : ℂ => z*(Complex.Gamma (s/a)/a)) (tsum_congr hterm)

end
end FujiiPaper
