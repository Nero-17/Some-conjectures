import Q494.SunAction
import Q494.EtaFrickePower

namespace Q494.Modular
open ModularGroup Matrix Function

private theorem delta_translate (z : ℂ) :
    ModularForm.eta (z+1)^24 = ModularForm.eta z^24 := by
  have h : Periodic.qParam 1 (z+1) = Periodic.qParam 1 z := by
    unfold Periodic.qParam
    simp only [Complex.ofReal_one, div_one, mul_add, mul_one]
    exact Complex.exp_periodic _
  have hp (w : ℂ) : Periodic.qParam 24 w ^ 24 = Periodic.qParam 1 w := by
    unfold Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, ModularForm.eta_q, mul_pow, hp, h]

private theorem delta_group (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∀ z : ℂ, 0 < z.im → ModularForm.eta (fracAct g.val z)^24 =
      rowValue g.val 1 z ^ 12 * ModularForm.eta z ^ 24 := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hg using Subgroup.closure_induction with
  | one =>
    intro z hz
    change ModularForm.eta (fracAct 1 z)^24 = rowValue 1 1 z ^ 12 * _
    simp [fracAct, rowValue, Matrix.one_apply]
  | mem g hg =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    intro z hz
    rcases hg with rfl | rfl
    · simpa [ModularGroup.S, fracAct, rowValue] using Eta.eta_fricke_pow z hz
    · simpa [ModularGroup.T, fracAct, rowValue] using delta_translate z
  | mul g h _ _ ig ih =>
    intro z hz
    have hn := positive_action h.val z (by rw [h.property]; decide) hz
    change ModularForm.eta (fracAct (g.val * h.val) z)^24 =
      rowValue (g.val * h.val) 1 z ^ 12 * _
    rw [fracAct_mul _ _ _ hn.1, rowValue_mul _ _ _ _ hn.1, ig _ hn.2, ih _ hz,
      mul_pow, mul_assoc]
  | inv g _ ig =>
    intro z hz
    have hn := positive_action (g⁻¹).val z (by rw [(g⁻¹).property]; decide) hz
    have e : g.val * (g⁻¹).val = (1 : IntMat) :=
      congrArg (fun a : Matrix.SpecialLinearGroup (Fin 2) ℤ => a.val) (mul_inv_cancel g)
    have a := fracAct_mul g.val (g⁻¹).val z hn.1
    have b := rowValue_mul g.val (g⁻¹).val 1 z hn.1
    rw [e, show fracAct 1 z = z by simp [fracAct, rowValue, Matrix.one_apply]] at a
    rw [e, show rowValue 1 1 z = 1 by simp [rowValue, Matrix.one_apply]] at b
    have c := ig _ hn.2
    rw [← a] at c
    rw [c, ← mul_assoc, ← mul_pow, mul_comm (rowValue (g⁻¹).val 1 z), ← b, one_pow, one_mul]

theorem sun_delta (M : IntMat) (hm : M.det = 1) (z : ℂ) (hz : 0 < z.im) :
    ModularForm.eta (fracAct M z)^24 = rowValue M 1 z ^ 12 * ModularForm.eta z ^24 :=
  delta_group ⟨M, hm⟩ z hz

end Q494.Modular
