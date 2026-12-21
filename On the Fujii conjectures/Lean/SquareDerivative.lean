import SquareMoments
import SquareCounting
import Mathlib.Analysis.Calculus.ParametricIntegral

open Complex Set Filter MeasureTheory
open scoped Topology
namespace FujiiPaper

/-- Uniform first derivative and continuity of the derivative in logarithmic
coordinates, from the first absolute moment on the inversion line. -/
private theorem oscillatory_first_moment {M : ℝ → ℂ} (hM : Integrable M)
    (h₁ : Integrable (fun t : ℝ => |t| * ‖M t‖)) :
    let F := fun u : ℝ => ∫ t : ℝ, M t * Complex.exp (-(t:ℂ)*I*u)
    Continuous (deriv F) ∧ ∀ u : ℝ, DifferentiableAt ℝ F u ∧
      ‖deriv F u‖ ≤ ∫ t : ℝ, |t| * ‖M t‖ := by
  intro F
  let H := fun (u t : ℝ) => M t * Complex.exp (-(t:ℂ)*I*u)
  let G := fun (u t : ℝ) => H u t * (-(t:ℂ)*I)
  have hnorm (u t : ℝ) : ‖H u t‖ = ‖M t‖ := by
    simp [H,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hnorm' (u t : ℝ) : ‖G u t‖ = |t| * ‖M t‖ := by
    simp [G,norm_mul,hnorm,Real.norm_eq_abs,mul_comm]
  have hm (u : ℝ) : AEStronglyMeasurable (H u) volume :=
    hM.aestronglyMeasurable.mul (by fun_prop)
  have hm' (u : ℝ) : AEStronglyMeasurable (G u) volume :=
    (hm u).mul (by fun_prop)
  have hd (u t : ℝ) : HasDerivAt (fun v => H v t) (G u t) u := by
    have h := ((((hasDerivAt_id (u:ℂ)).const_mul (-(t:ℂ)*I)).cexp).const_mul (M t)).comp_ofReal
    convert h using 1 <;> dsimp [H,G] <;> ring
  have hder (u : ℝ) : HasDerivAt F (∫ t : ℝ, G u t) u :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall hm)
      (hM.norm.mono' (hm u) (Eventually.of_forall fun t => (hnorm u t).le))
      (hm' u) (Eventually.of_forall fun t v _ => (hnorm' v t).le) h₁
      (Eventually.of_forall fun t v _ => hd v t)).2
  constructor
  · rw [show deriv F = fun u => ∫ t : ℝ, G u t from funext fun u => (hder u).deriv]
    exact continuous_of_dominated hm' (fun u => Eventually.of_forall fun t => (hnorm' u t).le)
      h₁ (Eventually.of_forall fun t => by dsimp [G,H]; fun_prop)
  · intro u
    refine ⟨(hder u).differentiableAt, ?_⟩
    rw [(hder u).deriv]
    simpa only [hnorm'] using norm_integral_le_integral_norm (μ := volume) (G u)

/-- On the line Re(s)=1/2, the normalized kernel has a bounded C¹ profile
in the log coordinate. Both bounds are uniform on a positive parameter box. -/
theorem kernel_half_line_profile (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∃ Q : ℝ → ℝ,
      Continuous (deriv Q) ∧ ∀ u : ℝ, DifferentiableAt ℝ Q u ∧
      |Q u| ≤ C ∧ |deriv Q u| ≤ C ∧
      kernel.K a r (Real.exp u) = Real.exp (-u/2) * Q u := by
  obtain ⟨K,hK,h⟩ := kernel_vertical_weight_box kernel ha₀ haa (r₁ := r₁) hr₀
    (by norm_num : 0 < (1/2:ℝ))
  let k : ℝ := 1/(2*Real.pi)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let B := fun t : ℝ => K*(1+t^2)⁻¹
  have hB : Integrable B := integrable_inv_one_add_sq.const_mul K
  have hnB : 0 ≤ ∫ t, B t := integral_nonneg fun t => by dsimp [B]; positivity
  refine ⟨k*(∫ t, B t),mul_nonneg hk hnB,?_⟩
  intro a hₐ r hᵣ
  let M := fun t : ℝ => mellin (fun v => (kernel.K a r v : ℂ)) (((1/2:ℝ):ℂ)+t*I)
  have hm : Integrable M := kernel_vertical_integrable kernel (ha₀.trans_le hₐ.1)
    (hr₀.trans_le hᵣ.1) (by norm_num : 0 < (1/2:ℝ))
  have hb (t : ℝ) : ‖M t‖ ≤ B t ∧ |t| * ‖M t‖ ≤ B t := by
    have hb' := h a hₐ r hᵣ t
    rw [Complex.mk_eq_add_mul_I] at hb'
    change (1+t^2)*(2+|t|)*‖M t‖ ≤ K at hb'
    dsimp only [B]
    rw [← div_eq_mul_inv]
    constructor <;> apply (le_div_iff₀ (by positivity)).mpr
    · calc
        _ = (1+t^2)*1*‖M t‖ := by ring
        _ ≤ (1+t^2)*(2+|t|)*‖M t‖ := by gcongr; linarith [abs_nonneg t]
        _ ≤ _ := hb'
    · calc
        _ = (1+t^2)*|t| * ‖M t‖ := by ring
        _ ≤ (1+t^2)*(2+|t|)*‖M t‖ := by gcongr; linarith
        _ ≤ _ := hb'
  have hi : Integrable (fun t : ℝ => |t| * ‖M t‖) :=
    hB.mono' ((by fun_prop : Measurable (fun t : ℝ => |t|)).aestronglyMeasurable.mul
      hm.norm.aestronglyMeasurable) (Eventually.of_forall fun t => by
        simpa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (norm_nonneg _))] using (hb t).2)
  let F := fun u : ℝ => ∫ t : ℝ, M t * Complex.exp (-(t:ℂ)*I*u)
  obtain ⟨hc,hd⟩ := oscillatory_first_moment hm hi
  let Q := fun u : ℝ => k * (F u).re
  have hQ (u : ℝ) : HasDerivAt Q (k * (deriv F u).re) u :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hd u).1.hasDerivAt).const_mul k
  have he : deriv Q = fun u => k * (deriv F u).re := funext fun u => (hQ u).deriv
  refine ⟨Q, he ▸ continuous_const.mul (Complex.continuous_re.comp hc), ?_⟩
  intro u
  have hnormF : ‖F u‖ ≤ ∫ t, B t := by
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hB
    exact Eventually.of_forall fun t => by
      simpa [Complex.norm_exp, Complex.mul_re, Complex.mul_im] using (hb t).1
  refine ⟨(hQ u).differentiableAt, ?_, ?_, ?_⟩
  · exact (abs_mul k (F u).re).le.trans (by rw [abs_of_nonneg hk]; gcongr; exact (Complex.abs_re_le_norm _).trans hnormF)
  · rw [he,abs_mul,abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((hd u).2.trans (integral_mono hi hB fun t => (hb t).2))) hk
  · have hinv := kernel_scaled_inversion kernel (σ := (1/2:ℝ)) (n := 1) (-u)
          (ha₀.trans_le hₐ.1) (hr₀.trans_le hᵣ.1) (by norm_num) (by norm_num)
    simp only [neg_neg,one_mul,Complex.ofReal_one,Complex.one_cpow,Complex.ofReal_neg] at hinv
    have hsplit (t : ℝ) : Complex.exp (((((1/2:ℝ):ℂ)+t*I)) * (-(u:ℂ))) =
        (Real.exp (-u/2):ℂ) * Complex.exp (-(t:ℂ)*I*u) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hsplit] at hinv
    have hval : (kernel.K a r (Real.exp u):ℂ) =
        k • ((Real.exp (-u/2):ℂ) * F u) := by
      rw [hinv]
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by dsimp only [M]; ring
    have hrval := congrArg Complex.re hval
    simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hrval
    dsimp only [Q]
    linarith only [hrval]

/-- On the actual square weight, multiplication by t and t² respectively
removes all dependence on the prime variable from the value and derivative bounds. -/
theorem square_weight_derivative_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y : ℝ,
      let f := fun t : ℝ => kernel.K a r (t^2 * Real.exp (-y))
      ContinuousOn (deriv f) (Ioi 0) ∧ ∀ t > 0, DifferentiableAt ℝ f t ∧
        |f t| * t ≤ D * Real.exp (y/2) ∧ |deriv f t| * t^2 ≤ D * Real.exp (y/2) := by
  obtain ⟨C,hC,h⟩ := kernel_half_line_profile kernel ha₀ haa (r₁ := r₁) hr₀
  refine ⟨3*C,by positivity,?_⟩
  intro a hₐ r hᵣ y f
  obtain ⟨Q,hc,hQ⟩ := h a hₐ r hᵣ
  let u := fun t : ℝ => 2*Real.log t-y
  have hu (t : ℝ) (ht : 0 < t) : HasDerivAt u (2/t) t := by
    simpa [u,div_eq_mul_inv] using ((Real.hasDerivAt_log ht.ne').const_mul 2).sub_const y
  have hf (t : ℝ) (ht : 0 < t) : f t = Real.exp (y/2) / t * Q (u t) := by
    have h₁ : Real.exp (u t) = t^2 * Real.exp (-y) := by
      simp [u,sub_eq_add_neg,two_mul,Real.exp_add,Real.exp_log ht,pow_two]
    have h₂ : Real.exp (-(u t)/2) = Real.exp (y/2)/t := by
      rw [show -(u t)/2 = y/2 - Real.log t by dsimp [u]; ring,Real.exp_sub,Real.exp_log ht]
    change kernel.K a r _ = _
    rw [← h₁,(hQ (u t)).2.2.2,h₂]
  let g := fun t : ℝ => Real.exp (y/2) / t^2 * (2*deriv Q (u t)-Q (u t))
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have h₁ := ((hasDerivAt_const t (Real.exp (y/2))).div (hasDerivAt_id t) ht.ne').mul
      ((hQ _).1.hasDerivAt.comp t (hu t ht))
    have he : f =ᶠ[𝓝 t] (fun v => Real.exp (y/2)/v * Q (u v)) :=
      (lt_mem_nhds ht).mono fun v hv => hf v hv
    apply HasDerivAt.congr_of_eventuallyEq _ he
    convert h₁ using 1 <;> dsimp [g] <;> field_simp <;> ring
  constructor
  · apply ContinuousOn.congr (f := g) _ (fun t ht => (hd t ht).deriv)
    have hcu : ContinuousOn u (Ioi 0) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
    have hcQ : Continuous Q := continuous_iff_continuousAt.mpr fun u => (hQ u).1.continuousAt
    intro t ht
    apply ContinuousWithinAt.mul
    · exact continuousWithinAt_const.div (continuousAt_id.pow 2).continuousWithinAt
        (pow_ne_zero _ (ne_of_gt ht))
    · exact (((hc.continuousAt.comp_continuousWithinAt (hcu t ht)).const_mul 2).sub
        (hcQ.continuousAt.comp_continuousWithinAt (hcu t ht)))
  · intro t ht
    refine ⟨(hd t ht).differentiableAt, ?_, ?_⟩
    · rw [hf t ht,abs_mul,abs_of_nonneg (div_nonneg (Real.exp_pos _).le ht.le)]
      calc
        _ = Real.exp (y/2)*|Q (u t)| := by field_simp <;> ring
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (hQ (u t)).2.1 (Real.exp_pos (y/2)).le,
          mul_nonneg hC (Real.exp_pos (y/2)).le]
    · rw [(hd t ht).deriv]
      change |Real.exp (y/2) / t^2 * _| * t^2 ≤ _
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.exp (y/2)/t^2)]
      have hb := abs_sub (2*deriv Q (u t)) (Q (u t))
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hb
      calc
        _ = |2*deriv Q (u t)-Q (u t)| * Real.exp (y/2) := by field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [(hQ (u t)).2.1,(hQ (u t)).2.2.1]) (Real.exp_pos _).le

/-- Central-window replacement for the arithmetic square sum with the
actual kernel, uniformly in both parameters. -/
theorem prime_square_central_density_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C Y : ℝ, 0 ≤ C ∧ 1 ≤ Y ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y ≥ Y,
      let l := Real.exp (y/4)
      let h := Real.exp (3*y/4)
      let f := fun t : ℝ => kernel.K a r (t^2 * Real.exp (-y))
      |(∑ p ∈ (Finset.Ioc ⌊l⌋₊ ⌊h⌋₊).filter Nat.Prime, f p) -
          ∫ t in Ioc l h, f t / Real.log t| ≤ C * Real.exp (y/2) / y^3 := by
  obtain ⟨D,hD,hd⟩ := square_weight_derivative_box kernel ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨C,Y,hC,hY,hw⟩ := prime_square_window_error
  refine ⟨C*D,Y,mul_nonneg hC hD,hY,?_⟩
  intro a hₐ r hᵣ y hy l h f
  have H := hd a hₐ r hᵣ y
  have hsub : Icc l h ⊆ Ioi (0:ℝ) := fun t ht => (Real.exp_pos _).trans_le ht.1
  exact hw y hy D hD f (fun t ht => (H.2 t (hsub ht)).1) (H.1.mono hsub)
    (fun t ht => (H.2 t (hsub ht)).2.1) (fun t ht => (H.2 t (hsub ht)).2.2)

/-- The upper prime tail is bounded by an absolutely summable inverse
square majorant after inversion on the line Re(s)=4. -/
theorem prime_square_upper_tail_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y : ℝ,
      let tail := fun p : Nat.Primes => if Real.exp (3*y/4) < (p.val:ℝ) then
        |kernel.K a r ((p.val:ℝ)^2 * Real.exp (-y))| else 0
      Summable tail ∧ ∑' p, tail p ≤ C * Real.exp (-y/2) := by
  obtain ⟨K,hK,h⟩ := scaled_kernel_bound_box kernel ha₀ haa (r₁ := r₁) hr₀ (by norm_num : 0 < (4:ℝ))
  let g := fun p : Nat.Primes => 1/(p.val:ℝ)^2
  have hg : Summable g := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).subtype Nat.Prime
  have hg' (p : Nat.Primes) : 0 ≤ g p := by dsimp [g]; positivity
  refine ⟨K * ∑' p, g p, mul_nonneg hK (tsum_nonneg hg'), ?_⟩
  intro a hₐ r hᵣ y tail
  have hn (p : Nat.Primes) : 0 ≤ tail p := by dsimp [tail]; split <;> positivity
  have hb (p : Nat.Primes) : tail p ≤ (K * Real.exp (-y/2)) * g p := by
    dsimp only [tail]
    split_ifs with hp
    · have hpos : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
      have hk := h a hₐ r hᵣ ((p.val:ℝ)^2) y (by positivity)
      rw [Complex.norm_real,Real.norm_eq_abs, Real.rpow_neg (sq_nonneg _),
        show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hk
      apply hk.trans
      have hpow : Real.exp (4*y) ≤ Real.exp (-y/2) * (p.val:ℝ)^6 := calc
        _ = Real.exp (-y/2) * Real.exp (3*y/4)^6 := by
          rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos _).le hp.le 6) (Real.exp_pos _).le
      dsimp [g]
      calc
        _ ≤ K*(Real.exp (-y/2)*(p.val:ℝ)^6)*(((p.val:ℝ)^2)^4)⁻¹ := by gcongr
        _ = _ := by field_simp <;> ring
    · exact mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (hg' p)
  have hmajor := hg.mul_left (K * Real.exp (-y/2))
  have hs := Summable.of_nonneg_of_le hn hb hmajor
  exact ⟨hs,(hs.tsum_le_tsum hb hmajor).trans_eq (by rw [tsum_mul_left]; ring)⟩

/-- The lower tail has at most exp(y/4) prime arguments. Inversion at
Re(s)=1/8 suffices to keep it below the two asymptotic terms. -/
theorem prime_square_lower_tail_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y ≥ (0:ℝ),
      let tail := fun p : Nat.Primes => if (p.val:ℝ) ≤ Real.exp (y/4) then
        |kernel.K a r ((p.val:ℝ)^2 * Real.exp (-y))| else 0
      Summable tail ∧ ∑' p, tail p ≤ C * Real.exp (3*y/8) := by
  obtain ⟨K,hK,h⟩ := scaled_kernel_bound_box kernel ha₀ haa (r₁ := r₁) hr₀
    (by norm_num : 0 < (1/8:ℝ))
  refine ⟨K,hK,?_⟩
  intro a hₐ r hᵣ y hy tail
  let S := (Finset.Icc 1 ⌊Real.exp (y/4)⌋₊).subtype Nat.Prime
  have hmem (p : Nat.Primes) : p ∈ S ↔ (p.val:ℝ) ≤ Real.exp (y/4) := by
    apply (Finset.mem_subtype (p := Nat.Prime) (a := p) (s := Finset.Icc 1 ⌊Real.exp (y/4)⌋₊)).trans
    rw [Finset.mem_Icc, Nat.le_floor_iff (Real.exp_pos _).le]
    exact and_iff_right p.property.one_le
  have hz (p : Nat.Primes) (hp : p ∉ S) : tail p = 0 := if_neg (mt (hmem p).mpr hp)
  have hs : HasSum tail (∑ p ∈ S, tail p) := hasSum_sum_of_ne_finset_zero hz
  have hc : (S.card:ℝ) ≤ Real.exp (y/4) := by
    apply le_trans _ (Nat.floor_le (Real.exp_pos _).le)
    exact_mod_cast (show S.card ≤ ⌊Real.exp (y/4)⌋₊ by
      rw [show S = _ from rfl, Finset.card_subtype]
      exact (Finset.card_filter_le ..).trans (by simp))
  have hb (p : Nat.Primes) (hp : p ∈ S) : tail p ≤ K * Real.exp (y/8) := by
    rw [show tail p = _ from if_pos ((hmem p).mp hp)]
    have hp' : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_le
    have hk := h a hₐ r hᵣ ((p.val:ℝ)^2) y (by positivity)
    rw [Complex.norm_real, Real.norm_eq_abs,show (1/8:ℝ)*y=y/8 by ring] at hk
    exact hk.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)))
  refine ⟨hs.summable,hs.tsum_eq.le.trans ?_⟩
  calc
    _ ≤ ∑ p ∈ S, K * Real.exp (y/8) := Finset.sum_le_sum hb
    _ = (S.card:ℝ) * (K * Real.exp (y/8)) := by simp
    _ ≤ Real.exp (y/4) * (K * Real.exp (y/8)) := by gcongr
    _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring

/-- Dilation by exp(y/2) identifies the central arithmetic density with the
truncated logarithmic density used in the two Mellin moments. -/
theorem square_density_change_variables (kernel : MellinFamily) (a r : ℝ) {y : ℝ} (hy : 0 < y) :
    let f := fun t : ℝ => kernel.K a r (t^2 * Real.exp (-y))/Real.log t
    let density := fun v : ℝ => if |2*Real.log v/y| ≤ 1/2 then
      ((1+2*Real.log v/y)⁻¹:ℝ) • (kernel.K a r (v^2):ℂ) else 0
    ((∫ t in Ioc (Real.exp (y/4)) (Real.exp (3*y/4)), f t : ℝ) : ℂ) =
      (2*Real.exp (y/2)/y : ℝ) • ∫ v in Ioi (0:ℝ), density v := by
  intro f density
  let E := Real.exp (y/2)
  let l := Real.exp (-y/4)
  let h := Real.exp (y/4)
  have hE : 0 < E := Real.exp_pos _
  have hl : 0 < l := Real.exp_pos _
  have hlh : l ≤ h := Real.exp_le_exp.mpr (by linarith)
  have hl' : E*l = Real.exp (y/4) := by dsimp [E,l]; rw [← Real.exp_add]; congr 1; ring
  have hh' : E*h = Real.exp (3*y/4) := by dsimp [E,h]; rw [← Real.exp_add]; congr 1; ring
  have hset : Icc l h ⊆ Ioi (0:ℝ) := fun v hv => hl.trans_le hv.1
  have test (v : ℝ) (hv : 0 < v) : |2*Real.log v/y| ≤ 1/2 ↔ v ∈ Icc l h := by
    rw [abs_le, le_div_iff₀ hy, div_le_iff₀ hy, mem_Icc]
    change _ ↔ Real.exp (-y/4) ≤ v ∧ v ≤ Real.exp (y/4)
    rw [← Real.exp_log hv] at ⊢
    simp only [Real.log_exp, Real.exp_le_exp]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  let g := fun v : ℝ => ((1+2*Real.log v/y)⁻¹:ℝ) • (kernel.K a r (v^2):ℂ)
  have hid : (∫ v in Ioi (0:ℝ), density v) = ∫ v in Ioc l h, g v := by
    calc
      _ = ∫ v in Ioi (0:ℝ), (Icc l h).indicator g v := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        simp only [density,Set.indicator_apply,test v hv,g]
      _ = _ := by rw [setIntegral_indicator measurableSet_Icc,Set.inter_eq_right.mpr hset,
        integral_Icc_eq_integral_Ioc]
  have heq (v : ℝ) (hv : v ∈ Ioc l h) : (f (E*v):ℂ) = (2/y:ℝ) • g v := by
    have hp := hl.trans hv.1
    have hs : (E*v)^2 * Real.exp (-y) = v^2 := by
      rw [mul_pow,show E^2 = Real.exp y by dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; ring,
        Real.exp_neg]
      field_simp
    have hd : y/2+Real.log v ≠ 0 := by
      have hh := Real.log_le_log hl hv.1.le
      dsimp [l] at hh
      rw [Real.log_exp] at hh
      linarith
    dsimp only [f,g]
    rw [hs,Real.log_mul hE.ne' hp.ne',show Real.log E = y/2 by exact Real.log_exp _]
    rw [smul_smul]
    have hc : (2/y) * (1 + 2*Real.log v/y)⁻¹ = (y/2+Real.log v)⁻¹ := by
      rw [show 1+2*Real.log v/y = (2/y)*(y/2+Real.log v) by field_simp [hy.ne'] <;> ring,
        mul_inv_rev]
      field_simp [hy.ne',hd]
    rw [hc,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_div]
    ring
  have H := intervalIntegral.integral_comp_mul_left (fun t => (f t : ℂ)) (a := l) (b := h) hE.ne'
  rw [intervalIntegral.integral_of_le hlh, intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hlh hE.le),
    hl',hh'] at H
  have he : (∫ v in Ioc l h, (f (E*v):ℂ)) = (2/y:ℝ) • ∫ v in Ioc l h, g v := by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioc heq
  rw [he] at H
  rw [hid]
  have ofR : ((∫ t in Ioc (Real.exp (y/4)) (Real.exp (3*y/4)), f t : ℝ) : ℂ) =
      ∫ t in Ioc (Real.exp (y/4)) (Real.exp (3*y/4)), (f t:ℂ) := integral_ofReal.symm
  rw [ofR]
  calc
    _ = E • (E⁻¹ • ∫ t in Ioc (Real.exp (y/4)) (Real.exp (3*y/4)), (f t:ℂ)) := by
      rw [smul_smul,mul_inv_cancel₀ hE.ne',one_smul]
    _ = _ := by rw [← H,smul_smul]; congr 1; dsimp [E]; ring

/-- Two explicit Mellin coefficients for the finite central prime-square
sum. The error constant is uniform on the entire positive parameter box. -/
theorem prime_square_central_two_terms_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C Y : ℝ, 0 ≤ C ∧ 1 ≤ Y ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y ≥ Y,
      let l := Real.exp (y/4)
      let h := Real.exp (3*y/4)
      let M := mellin (fun t => (kernel.K a r t:ℂ))
      ‖((∑ p ∈ (Finset.Ioc ⌊l⌋₊ ⌊h⌋₊).filter Nat.Prime,
          kernel.K a r ((p:ℝ)^2 * Real.exp (-y)) : ℝ):ℂ) -
          (Real.exp (y/2)/y : ℝ) • (M (1/2) - deriv M (1/2)/y)‖ ≤
        C * Real.exp (y/2) / y^3 := by
  obtain ⟨A,Y,hA,hY,h⟩ := prime_square_central_density_box kernel ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨B,hB⟩ := square_density_two_terms_box kernel ha₀ haa (r₁ := r₁) hr₀
  refine ⟨A+2*|B|,Y,by positivity,hY,?_⟩
  intro a hₐ r hᵣ y hy l hi M
  have hp : 0 < y := by linarith
  let f := fun t : ℝ => kernel.K a r (t^2*Real.exp (-y))
  let S := ∑ p ∈ (Finset.Ioc ⌊l⌋₊ ⌊hi⌋₊).filter Nat.Prime, f p
  let J := ∫ t in Ioc l hi, f t / Real.log t
  let E := Real.exp (y/2)
  let U := M (1/2)/2-deriv M (1/2)/(2*y)
  let density := fun v : ℝ => if |2*Real.log v/y| ≤ 1/2 then
      ((1+2*Real.log v/y)⁻¹:ℝ) • (kernel.K a r (v^2):ℂ) else 0
  have hd : ‖(S:ℂ)-(J:ℂ)‖ ≤ A*E/y^3 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h a hₐ r hᵣ y hy
  have hM : ‖(∫ v in Ioi (0:ℝ), density v)-U‖ ≤ |B|/y^2 :=
    (hB a hₐ r hᵣ y hp).trans (div_le_div_of_nonneg_right (le_abs_self B) (sq_nonneg _))
  have he : (J:ℂ) = (2*E/y) • ∫ v in Ioi (0:ℝ), density v := square_density_change_variables kernel a r hp
  have hmain : (2*E/y) • U = (E/y) • (M (1/2)-deriv M (1/2)/y) := by
    dsimp [U]
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  change ‖(S:ℂ)-_‖ ≤ _
  rw [← hmain]
  have htri := dist_triangle (S:ℂ) (J:ℂ) ((2*E/y) • U)
  simp only [dist_eq_norm] at htri
  apply htri.trans
  rw [he,← smul_sub,norm_smul,Real.norm_of_nonneg (by dsimp [E]; positivity : 0 ≤ 2*E/y)]
  rw [he] at hd
  calc
    _ ≤ A*E/y^3 + (2*E/y)*(|B|/y^2) := add_le_add hd (mul_le_mul_of_nonneg_left hM (by dsimp [E]; positivity))
    _ = _ := by dsimp [E]; field_simp <;> ring

end FujiiPaper
