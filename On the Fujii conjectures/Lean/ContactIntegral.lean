import Paper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

namespace FujiiPaper
open Set Filter MeasureTheory Real
open scoped Topology

/-- At a spectral maximum the difference along the backwards orbit is
nonnegative. A bounded first derivative supplies the linear bound at zero.
One strict drop on the orbit forces a strictly positive digamma integral. -/
theorem contact_integral_pos {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (gap : ℝ → ℝ) (hc : Continuous gap)
    (hg : ∀ v > 0, 0 ≤ gap v ∧ gap v ≤ L*v)
    (hstrict : ∃ v > 0, 0 < gap v) :
    IntegrableOn (fun v => gap v * exp (-v/2) / (1-exp (-a*v))) (Ioi 0) ∧
      0 < ∫ v in Ioi 0, gap v * exp (-v/2) / (1-exp (-a*v)) := by
  let C := L/a*(1+4*a)
  have hd {v : ℝ} (hv : 0 < v) : 0 < 1-exp (-a*v) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))
  have bound (v : ℝ) (hv : 0 < v) :
      gap v * exp (-v/2) / (1-exp (-a*v)) ≤ C*exp ((-1/4)*v) := by
    have hprod : exp (a*v)*exp (-a*v) = 1 := by rw [← exp_add]; ring_nf; simp
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (a*v)) (exp_pos (-a*v)).le
    rw [hprod] at ht
    have hlin : a*v ≤ (1+a*v)*(1-exp (-a*v)) := by linarith
    have hscale : gap v / (1-exp (-a*v)) ≤ L/a*(1+a*v) := by
      apply (div_le_iff₀ (hd hv)).mpr
      have hh := mul_le_mul_of_nonneg_left hlin (div_nonneg hL ha.le)
      calc
        _ ≤ L*v := (hg v hv).2
        _ = L/a*(a*v) := by field_simp <;> ring
        _ ≤ _ := by linarith only [hh]
    have hvexp := add_one_le_exp (v/4)
    have hlin' : 1+a*v ≤ (1+4*a)*exp (v/4) := by
      nlinarith [mul_nonneg ha.le (show 0 ≤ exp (v/4)-v/4 by linarith)]
    calc
      _ = (gap v / (1-exp (-a*v))) * exp (-v/2) := by ring
      _ ≤ (L/a*((1+4*a)*exp (v/4))) * exp (-v/2) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact hscale.trans (mul_le_mul_of_nonneg_left hlin' (div_nonneg hL ha.le))
      _ = C*exp ((-1/4)*v) := by
        dsimp [C]; rw [show (-1/4:ℝ)*v = v/4 + -v/2 by ring, exp_add]; ring
  have hi : IntegrableOn (fun v => gap v * exp (-v/2) / (1-exp (-a*v))) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1/4:ℝ)<0) 0).const_mul C).mono'
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (hg v hv).1 (exp_pos _).le) (hd hv).le)]
      exact bound v hv
  refine ⟨hi, (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).mpr ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact div_nonneg (mul_nonneg (hg v hv).1 (exp_pos _).le) (hd hv).le
  · obtain ⟨v,hv,hp⟩ := hstrict
    have hopen : IsOpen (Ioi (0:ℝ) ∩ gap ⁻¹' Ioi 0) := isOpen_Ioi.inter (isOpen_Ioi.preimage hc)
    apply lt_of_lt_of_le (hopen.measure_pos volume ⟨v,hv,hp⟩) (measure_mono ?_)
    intro x hx
    exact ⟨(div_pos (mul_pos hx.2 (exp_pos _)) (hd hx.1)).ne', hx.1⟩

/-- The backwards orbit visits an open set below the maximum. Combining the
digamma identity at contact points with compactness makes the two-term
estimate uniformly negative, even if the orbit only approaches a maximum. -/
theorem critical_margin_of_dense_translates {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {a r L : ℝ} (ha : 0 < a) (hr : 0 < r) (hL : 0 ≤ L)
    (F D : P → ℝ) (shift : P → ℝ → P)
    (hF : Continuous F) (hD : Continuous D) (hshift : ∀ p, Continuous (shift p))
    (hdense : ∀ p, DenseRange (fun u : Ioi (0:ℝ) => shift p u))
    (hmax : ∀ p, F p ≤ 0) (hlow : ∃ q, F q < 0)
    (hinc : ∀ p u, 0 < u → F p - F (shift p u) ≤ L*u)
    (hder : ∀ p, F p = 0 → D p = r * ∫ u in Ioi 0,
      (F p - F (shift p u)) * exp (-u/2) / (1-exp (-a*u))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y : ℝ in atTop, ∀ p, y*F p-D p ≤ -δ := by
  obtain ⟨q,hq⟩ := hlow
  have contact (p : P) (hp : F p = 0) : 0 < D p := by
    have hopen : IsOpen (F ⁻¹' Iio 0) := isOpen_Iio.preimage hF
    obtain ⟨u,hu⟩ := (hdense p).exists_mem_open hopen ⟨q,hq⟩
    rw [hder p hp]
    apply mul_pos hr
    apply (contact_integral_pos ha hL (fun u => F p - F (shift p u))
      (continuous_const.sub (hF.comp (hshift p))) _ _).2
    · intro u hu
      exact ⟨sub_nonneg.mpr ((hmax _).trans hp.ge), hinc p u hu⟩
    · exact ⟨u.val,u.property,sub_pos.mpr ((show F (shift p u) < 0 from hu).trans_le hp.ge)⟩
  obtain ⟨δ,hδ,he⟩ := uniform_critical_margin isCompact_univ ⟨q, Set.mem_univ q⟩
    F D hF.continuousOn hD.continuousOn (fun p _ => hmax p) (fun p _ => contact p)
  exact ⟨δ,hδ,he.mono (fun y hy p => hy p (Set.mem_univ p))⟩

end FujiiPaper
