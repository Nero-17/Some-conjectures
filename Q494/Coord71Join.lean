import Q494.Coord71Trace
import Q494.Coord71Growth
import Q494.Coord71JetLimit
import Q494.Coord71Fricke
import Q494.Coord71Sym
import Q494.Coord71Degree

namespace Q494.Modular
open Q494.Eta

theorem coord71_actual {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (z : ℂ) (hz : 0 < z.im) :
    coord71H z + 4 ≠ 0 ∧ sunU z = uOfH (coord71H z) ∧
    coord71H (fracAct sunTwo z) = wTwo (coord71H z) ∧
    coord71H (fracAct sunTen z) = 20 / coord71H z := by
  obtain ⟨c, _, h₂⟩ := coord71_two_constant
  obtain ⟨ha,hb,hi⟩ := coord71_limits
  obtain ⟨hA,hB⟩ := coord71_F_limits c 20 (by norm_num) coord71_fricke_mul ha hi
  have hf := coord71_sym_constant _ (coord71_diff c) (coord71_level h c)
    (coord71_two c h₂) _ _ hA hB
  obtain ⟨hc, he⟩ := coord71_identify c hf ha hb
  obtain ⟨hd,hu⟩ := he z hz
  have hn := coord71_ne hz
  refine ⟨hd, hu, ?_, (eq_div_iff hn).mpr ?_⟩
  · have hw : coord71H z * coord71H (fracAct sunTwo z) = c * sunU z := h₂ z hz
    apply mul_left_cancel₀ hn
    rw [hw, hc, hu, uOfH, wTwo]
    ring
  · rw [mul_comm]
    exact coord71_fricke_mul z hz

theorem coord71_t_actual {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (z : ℂ) (hz : 0 < z.im) :
    sunT sunU z = tNumerator.eval (coord71H z) / tDenominator.eval (coord71H z) := by
  obtain ⟨hd,hu,_⟩ := coord71_actual h z hz
  have he : coord71H z + 5 ≠ 0 := by
    intro hh
    apply (sunU_regular z hz).1
    rw [hu, uOfH, hh, mul_zero, zero_div]
  rw [t_eval _ (coord71_ne hz) he hd, sunT, hu]

end Q494.Modular
