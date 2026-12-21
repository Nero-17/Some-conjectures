import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic

/-! On the Fujii conjectures. The exact manuscript revision is recorded in README.md.
The three main theorems and the complete-monotonicity corollary below are propositions. Subsequent theorems give
checked portions of the proofs with their actual analytic premises. -/

open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace FujiiPaper
noncomputable section

/-- A positive continuous density characterized by its real Mellin moments
for all positive arguments, with integrability required at each argument. -/
structure MellinFamily where
  K : ℝ → ℝ → ℝ → ℝ
  positive : ∀ a r t, 0 < a → 0 < r → 0 < t → 0 < K a r t
  continuousOn : ∀ a r, 0 < a → 0 < r → ContinuousOn (K a r) (Ioi 0)
  moments : ∀ a r s : ℝ, 0 < a → 0 < r → 0 < s →
    IntegrableOn (fun t => K a r t * t ^ (s-1)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), K a r t * t ^ (s-1)) = (Real.Gamma (s/a) / a)^r

def race (kernel : MellinFamily) (a r X : ℝ) : ℝ :=
  (∑' p : {p : ℕ // p.Prime ∧ p % 4 = 1}, kernel.K a r ((p.val : ℝ)/X)) -
  (∑' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, kernel.K a r ((p.val : ℝ)/X))

def Oscillates (f : ℝ → ℝ) : Prop :=
  (∀ B : ℝ, ∃ᶠ X in atTop, B < f X) ∧ (∀ B : ℝ, ∃ᶠ X in atTop, f X < B)

def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧ ∀ j : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ)^j * iteratedDeriv j f x

def criticalOrder (kernel : MellinFamily) (a : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ Tendsto (race kernel a r) atTop atBot}

def globalOrder (kernel : MellinFamily) (a : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∀ X : ℝ, 0 < X → race kernel a r X ≤ 0}

def ExponentialSlice (kernel : MellinFamily) (α : ℝ) : Prop :=
  (∀ a : ℝ, 0 < a → a ≤ α →
    (∀ X : ℝ, 0 < X → race kernel a 1 X < 0) ∧ Tendsto (race kernel a 1) atTop atBot) ∧
  (∀ a : ℝ, α < a → Oscillates (race kernel a 1))

def IntegerSlice (kernel : MellinFamily) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∀ X : ℝ, 0 < X → race kernel 1 k X < 0) ∧ Tendsto (race kernel 1 k) atTop atBot ∧
    (CompletelyMonotone (fun x => -race kernel 1 k (1/x)) ↔ 2 ≤ k)

def ThresholdGeometry (kernel : MellinFamily) (α : ℝ) : Prop :=
  criticalOrder kernel 1 < 1/5 ∧ 1/5 < globalOrder kernel 1 ∧
  ∀ᶠ a in 𝓝 α, criticalOrder kernel a = globalOrder kernel a

def LaplaceCriterion (kernel : MellinFamily) : Prop :=
  ∀ a r : ℝ, 0 < a → 0 < r →
    (CompletelyMonotone (fun z => -race kernel a r (z ^ (-1/a))) ↔ 1 + globalOrder kernel a ≤ r)

/-- Targets of the three main theorems and the final corollary, sharing the same critical exponent. -/
def PaperConclusions (kernel : MellinFamily) : Prop :=
  ∃ α : ℝ, 10 < α ∧ α < 45 ∧ ExponentialSlice kernel α ∧
    IntegerSlice kernel ∧ ThresholdGeometry kernel α ∧ LaplaceCriterion kernel

/-- The arithmetic input of the manuscript, with beta given by the analytic
continuation of the periodic Dirichlet series of the actual mod-four character. -/
def BetaCriticalLine : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    ZMod.LFunction (fun n : ZMod 4 => (ZMod.χ₄ n : ℂ)) s = 0 → s.re = 1/2

/-- Full verification target. Existence of the Mellin family is included. -/
def ManuscriptTheorem : Prop :=
  BetaCriticalLine → Nonempty MellinFamily ∧ ∀ kernel : MellinFamily, PaperConclusions kernel

/-- The unconditional failure at exponent 45, proved in the paragraph after
the first theorem in Section 2 of the public manuscript. -/
def UnconditionalFailure45 : Prop :=
  ∀ kernel : MellinFamily, ¬ Tendsto (race kernel 45 1) atTop atBot

/-- The qualitative classification of the two order thresholds in Section 3. -/
def OrderClassification (kernel : MellinFamily) : Prop :=
  ContinuousOn (criticalOrder kernel) (Ioi 0) ∧ StrictMonoOn (criticalOrder kernel) (Ioi 0) ∧
  ∀ a > 0, 0 < criticalOrder kernel a ∧ criticalOrder kernel a ≤ globalOrder kernel a ∧
    (∀ r > 0, r < criticalOrder kernel a → Oscillates (race kernel a r)) ∧
    (∀ r > 0, Tendsto (race kernel a r) atTop atBot ↔ criticalOrder kernel a ≤ r) ∧
    {r : ℝ | 0 < r ∧ ∀ X > 0, race kernel a r X ≤ 0} = Ici (globalOrder kernel a)

/-- Separate the unconditional assertion from the conclusions using the
critical line for the nonprincipal character modulo four. -/
def SectionTwoThreeConclusions : Prop :=
  UnconditionalFailure45 ∧ ManuscriptTheorem ∧
    (BetaCriticalLine → ∀ kernel : MellinFamily, OrderClassification kernel)

theorem failure45_of_first_order_transfer (kernel : MellinFamily)
    (htransfer : Tendsto (race kernel 45 1) atTop atBot → Tendsto (race kernel 1 1) atTop atBot)
    (hlandau : Tendsto (race kernel 1 1) atTop atBot → BetaCriticalLine)
    (hconditional : BetaCriticalLine → PaperConclusions kernel) :
    ¬ Tendsto (race kernel 45 1) atTop atBot := by
  intro h
  obtain ⟨α, _, hα, hslice, _⟩ := hconditional (hlandau (htransfer h))
  have hpos := ((hslice.2 45 hα).1 0)
  exact (hpos.and_eventually (h.eventually (eventually_lt_atBot (0:ℝ)))).exists.elim
    (fun _ hx => (not_lt_of_ge hx.1.le) hx.2)

/-- The shifted nontrivial poles in the two contour moves of Lemma 3.1. -/
theorem shifted_zero_lines (hβ : BetaCriticalLine) {ρ : ℂ}
    (hlo : 0 < ρ.re) (hhi : ρ.re < 1)
    (hz : ZMod.LFunction (fun n : ZMod 4 => (ZMod.χ₄ n : ℂ)) ρ = 0) (u : ℝ) :
    (0 ≤ u → u ≤ 1/8 → 1/4 < (ρ-(u:ℂ)).re ∧ (ρ-(u:ℂ)).re < 2) ∧
    (1/8 ≤ u → (ρ-(u:ℂ)).re < 7/16) := by
  simp only [Complex.sub_re, Complex.ofReal_re, hβ ρ hlo hhi hz]
  constructor
  · intro h₁ h₂
    constructor <;> linarith
  · intro hu
    linarith

/-- After X=exp(y), each nontrivial zero has the common amplitude exp(y/2). -/
theorem critical_phase {ρ : ℂ} (hρ : ρ.re = 1/2) (y : ℝ) :
    Complex.exp (ρ * y) = (Real.exp (y/2) : ℂ) * Complex.exp (Complex.I * (ρ.im*y : ℝ)) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hρ]
  ring

/-- Only the weakening of the PNT error used for the prime squares.
The stronger RH estimate for the actual prime count is an arithmetic input. -/
theorem weaken_prime_count_error {E : ℝ → ℝ}
    (h : E =O[atTop] (fun t : ℝ => Real.sqrt t * Real.log t)) :
    E =O[atTop] (fun t : ℝ => t / (Real.log t)^4) := by
  apply h.trans
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  have hpow := (isLittleO_log_rpow_rpow_atTop 5 (by norm_num : (0:ℝ) < 1/2)).bound zero_lt_one
  filter_upwards [hpow, eventually_gt_atTop (1:ℝ)] with t ht ht1
  have ht0 : 0 ≤ t := by linarith
  have hlog := Real.log_pos ht1
  have h5 : (Real.log t)^5 ≤ Real.sqrt t := by
    simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog.le _),
      abs_of_nonneg (Real.rpow_nonneg ht0 _)] at ht
    rw [← Real.rpow_natCast (Real.log t) 5, Real.sqrt_eq_rpow]
    exact ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg t) hlog.le),
    abs_of_nonneg (div_nonneg ht0 (pow_nonneg hlog.le 4))]
  rw [le_div_iff₀ (pow_pos hlog 4)]
  calc
    _ = Real.sqrt t * (Real.log t)^5 := by ring
    _ ≤ Real.sqrt t * Real.sqrt t := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg t)
    _ = t := Real.mul_self_sqrt ht0

/-- The manuscript's counterexample at exponent 21, conditional on the
spectral classification and the certified upper bracket. -/
theorem oscillation_twenty_one (kernel : MellinFamily) {α : ℝ}
    (h : ExponentialSlice kernel α) (hhi : α < 20.404424091) :
    Oscillates (race kernel 21 1) ∧ ¬ Tendsto (race kernel 21 1) atTop atBot := by
  have hos := h.2 21 (by linarith)
  refine ⟨hos, fun hlim => ?_⟩
  obtain ⟨X, hpos, hneg⟩ := ((hos.1 0).and_eventually (hlim.eventually (eventually_lt_atBot (0:ℝ)))).exists
  exact (not_lt_of_ge hpos.le) hneg

/-- Extract the unique transition exponent from the two spectral enclosures.
Only monotonicity on positive exponents is assumed. -/
theorem spectral_transition {score : ℝ → ℝ}
    (hc : ContinuousOn score (Ioi 0)) (hm : StrictMonoOn score (Ioi 0))
    (hlo : score 20.404423534 < 1) (hhi : 1 < score 20.404424091) :
    ∃ α : ℝ, 20.404423534 < α ∧ α < 20.404424091 ∧ score α = 1 ∧
      (∀ a : ℝ, 0 < a → (score a < 1 ↔ a < α) ∧ (score a = 1 ↔ a = α) ∧
        (1 < score a ↔ α < a)) := by
  have hI : Icc (20.404423534 : ℝ) 20.404424091 ⊆ Ioi 0 :=
    fun a ha => lt_of_lt_of_le (by norm_num) ha.1
  obtain ⟨α, hα, heq⟩ :=
    intermediate_value_Ioo (by norm_num : (20.404423534 : ℝ) ≤ 20.404424091)
      (hc.mono hI) (show 1 ∈ Ioo _ _ from ⟨hlo, hhi⟩)
  refine ⟨α, hα.1, hα.2, heq, ?_⟩
  intro a ha
  have hαpos : α ∈ Ioi (0 : ℝ) := lt_trans (by norm_num) hα.1
  rw [← heq]
  exact ⟨hm.lt_iff_lt ha hαpos, hm.eq_iff_eq ha hαpos, hm.lt_iff_lt hαpos ha⟩

/-- Critical-orbit step of Lemma 3.2. A second coefficient strictly positive
on the contact set gives a uniform negative margin on the whole orbit closure. -/
theorem uniform_critical_margin {P : Type*} [TopologicalSpace P] {K : Set P}
    (hc : IsCompact K) (hne : K.Nonempty) (F D : P → ℝ)
    (hF : ContinuousOn F K) (hD : ContinuousOn D K)
    (hn : ∀ p ∈ K, F p ≤ 0) (hcontact : ∀ p ∈ K, F p = 0 → 0 < D p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ p ∈ K, y * F p - D p ≤ -c := by
  have hmax : ContinuousOn (fun p => max (-F p) (D p)) K := by
    intro p hp
    exact (hF p hp).neg.sup (hD p hp)
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne hmax
  obtain ⟨q, hq, hdmin⟩ := hc.exists_isMinOn hne hD
  let c := max (-F p) (D p)
  have hpos : 0 < c := by
    rcases (hn p hp).lt_or_eq with h | h
    · exact lt_of_lt_of_le (neg_pos.mpr h) (le_max_left _ _)
    · exact lt_of_lt_of_le (hcontact p hp h) (le_max_right _ _)
  refine ⟨c, hpos, ?_⟩
  filter_upwards [eventually_ge_atTop (max 0 ((c - D q)/c))] with y hy z hz
  have hy0 : 0 ≤ y := (le_max_left _ _).trans hy
  have hyc : c - D q ≤ y*c := (div_le_iff₀ hpos).mp ((le_max_right _ _).trans hy)
  have hcase : c ≤ max (-F z) (D z) := hmin hz
  rcases le_max_iff.mp hcase with h | h
  · have hzF : F z ≤ -c := by linarith
    have hmul := mul_le_mul_of_nonneg_left hzF hy0
    have hzD : D q ≤ D z := hdmin hz
    linarith
  · have hmul := mul_nonpos_of_nonneg_of_nonpos hy0 (hn z hz)
    linarith

/-- In the critical-scale bound, sqrt(X)/(log X)^2 grows to infinity. -/
theorem endpoint_divergence (f : ℝ → ℝ)
    (h : ∀ᶠ X in atTop, f X ≤ -(0.8 : ℝ) * (Real.sqrt X / (Real.log X)^2)) :
    Tendsto f atTop atBot := by
  have grow : Tendsto (fun X : ℝ => Real.sqrt X / (Real.log X)^2) atTop atTop := by
    apply ((tendsto_exp_mul_div_rpow_atTop 2 (1/2) (by norm_num)).comp
      Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
    simp only [Function.comp_apply, Real.rpow_two]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    ring_nf
  apply tendsto_atBot_mono' _ h
  exact (tendsto_const_mul_atBot_iff_neg grow).2 (by norm_num)

/-- Compact middle-scale argument in the proof of threshold coalescence. -/
theorem critical_slice_negative_near (S : ℝ → ℝ → ℝ) (α L U : ℝ)
    (hcont : ∀ X ∈ Icc L U, ContinuousAt (fun z : ℝ × ℝ => S z.1 z.2) (α,X))
    (hmid : ∀ X ∈ Icc L U, S α X < 0)
    (hsmall : ∀ᶠ a in 𝓝 α, ∀ X, 0 < X → X < L → S a X < 0)
    (hlarge : ∀ᶠ a in 𝓝 α, ∀ X, U < X → S a X < 0) :
    ∀ᶠ a in 𝓝 α, ∀ X, 0 < X → S a X < 0 := by
  have mid : ∀ᶠ a in 𝓝 α, ∀ X ∈ Icc L U, S a X < 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun X hX => (hcont X hX).eventually_lt continuousAt_const (hmid X hX))
  filter_upwards [hsmall, mid, hlarge] with a hs hm hl X hX
  by_cases hL : X < L
  · exact hs X hX hL
  by_cases hU : U < X
  · exact hl X hU
  exact hm X ⟨le_of_not_gt hL, le_of_not_gt hU⟩

/-- A finite-scale reversal and a closed upper interval force strict
separation from its lower endpoint. -/
theorem finite_reversal (kernel : MellinFamily) {a r X : ℝ} (hX : 0 < X)
    (hupper : globalOrder kernel a ≤ r → ∀ Y, 0 < Y → race kernel a r Y ≤ 0)
    (hpos : 0 < race kernel a r X) : r < globalOrder kernel a :=
  lt_of_not_ge (fun h => (not_le_of_gt hpos (hupper h X hX)))

/-- Once the two uniform tails of the critical sum have been bounded, the
strict sign on a single compact slice forces equality of the two true infima
throughout a neighbourhood. -/
theorem coalescence_of_uniform_tails (kernel : MellinFamily) (α L U : ℝ)
    (horder : ∀ᶠ a in 𝓝 α, 0 < criticalOrder kernel a ∧ criticalOrder kernel a ≤ globalOrder kernel a)
    (hcont : ∀ X ∈ Icc L U, ContinuousAt
      (fun z : ℝ × ℝ => race kernel z.1 (criticalOrder kernel z.1) z.2) (α,X))
    (hmid : ∀ X ∈ Icc L U, race kernel α (criticalOrder kernel α) X < 0)
    (hsmall : ∀ᶠ a in 𝓝 α, ∀ X, 0 < X → X < L → race kernel a (criticalOrder kernel a) X < 0)
    (hlarge : ∀ᶠ a in 𝓝 α, ∀ X, U < X → race kernel a (criticalOrder kernel a) X < 0) :
    ∀ᶠ a in 𝓝 α, criticalOrder kernel a = globalOrder kernel a := by
  have hneg := critical_slice_negative_near (fun a => race kernel a (criticalOrder kernel a))
    α L U hcont hmid hsmall hlarge
  filter_upwards [horder, hneg] with a ha hs
  apply le_antisymm ha.2
  apply csInf_le
  · exact ⟨0, fun r hr => hr.1.le⟩
  · exact ⟨ha.1, fun X hX => (hs X hX).le⟩

theorem three_prime_margin {S approximation quadrature tail : ℝ}
    (hs : approximation - quadrature - tail ≤ S) (hp : 0.116 < approximation)
    (hq : quadrature < 0.00091) (ht : tail < 0.011782) : 0.103 < S := by linarith

/-- Order classification in the Laplace theorem. For r>1 the identification
of the representing measure reads off the sign at order r-1. Below order
one, convolution by the complementary positive kernel transfers monotonicity
to the forbidden order one. -/
theorem laplaceCriterion_of_sign_representation (kernel : MellinFamily)
    (hg : ∀ a > 0, 0 < globalOrder kernel a)
    (horders : ∀ a > 0, ∀ q > 0,
      (∀ X > 0, race kernel a q X ≤ 0) ↔ globalOrder kernel a ≤ q)
    (hdensity : ∀ a > 0, ∀ q > 0,
      CompletelyMonotone (fun z => -race kernel a (q+1) (z ^ (-1/a))) ↔
      ∀ X > 0, race kernel a q X ≤ 0)
    (hone : ∀ a > 0, ¬ CompletelyMonotone (fun z => -race kernel a 1 (z ^ (-1/a))))
    (hdilation : ∀ a > 0, ∀ r > 0, r < 1 →
      CompletelyMonotone (fun z => -race kernel a r (z ^ (-1/a))) →
      CompletelyMonotone (fun z => -race kernel a 1 (z ^ (-1/a)))) :
    LaplaceCriterion kernel := by
  intro a r ha hr
  rcases lt_trichotomy r 1 with h | rfl | h
  · exact iff_of_false (fun hm => hone a ha (hdilation a ha r hr h hm)) (by linarith [hg a ha])
  · exact iff_of_false (hone a ha) (by linarith [hg a ha])
  · have hq : 0 < r-1 := by linarith
    have eq := (hdensity a ha (r-1) hq).trans (horders a ha (r-1) hq)
    rw [sub_add_cancel] at eq
    exact eq.trans (by constructor <;> intro h' <;> linarith)

end
end FujiiPaper
