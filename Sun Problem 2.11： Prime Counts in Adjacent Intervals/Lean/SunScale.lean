import SunDefs
import SunPiAsymptotic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

open Filter Asymptotics

namespace Sun

private theorem pn_cast_atTop : Tendsto (fun n : ℕ => (pn n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono ?_ (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop)
  intro n
  exact Nat.cast_le.mpr ((Nat.le_succ n).trans (pn_ge n))

private theorem pn_div_log_asymptotic :
    (fun n : ℕ => (pn n : ℝ) / Real.log (pn n)) ~[atTop] (fun n : ℕ => (n : ℝ)) := by
  refine (pi_asymptotic.comp_tendsto pn_cast_atTop).symm.congr_right ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change (Nat.primeCounting ⌊(pn n : ℝ)⌋₊ : ℝ) = (n : ℝ)
  rw [Nat.floor_natCast, primeCounting_pn hn]

theorem log_pn_asymptotic :
    (fun n : ℕ => Real.log (pn n)) ~[atTop] (fun n : ℕ => Real.log n) := by
  have hsmall : (fun n : ℕ => Real.log (Real.log (pn n))) =o[atTop]
      (fun n : ℕ => Real.log (pn n)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto (Real.tendsto_log_atTop.comp pn_cast_atTop)
  refine (IsEquivalent.sub_isLittleO IsEquivalent.refl hsmall).symm.trans ?_
  refine (pn_div_log_asymptotic.log tendsto_natCast_atTop_atTop).congr_left ?_
  filter_upwards [pn_cast_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
  exact Real.log_div (zero_lt_one.trans hn).ne' (Real.log_pos hn).ne'

theorem pn_asymptotic :
    (fun n : ℕ => (pn n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ) * Real.log n) := by
  refine (pn_div_log_asymptotic.mul log_pn_asymptotic).congr_left ?_
  filter_upwards [pn_cast_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
  exact div_mul_cancel₀ (pn n : ℝ) (Real.log_pos hn).ne'

theorem topX_asymptotic :
    (fun n : ℕ => topX n) ~[atTop] (fun n : ℕ => (n : ℝ) * Real.log n) := by
  have hconst : (fun _ : ℕ => (2 : ℝ)) =o[atTop] (fun n : ℕ => Real.log n) :=
    (Real.isLittleO_const_log_atTop (c := 2)).comp_tendsto tendsto_natCast_atTop_atTop
  have hlinear : (fun n : ℕ => 2 * (n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log n) :=
    ((isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul_isLittleO hconst).congr_left
      (fun n => mul_comm (n : ℝ) 2)
  exact pn_asymptotic.add_isLittleO hlinear

theorem log_topX_asymptotic :
    (fun n : ℕ => Real.log (topX n)) ~[atTop] (fun n : ℕ => Real.log n) :=
  ((topX_asymptotic.trans pn_asymptotic.symm).log pn_cast_atTop).trans log_pn_asymptotic

theorem topX_tendsto : Tendsto topX atTop atTop :=
  (pn_asymptotic.trans topX_asymptotic.symm).tendsto_atTop pn_cast_atTop

end Sun
