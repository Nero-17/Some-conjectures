import Q494.SunLaws
import Q494.ModularTrace

namespace Q494.Modular

open Polynomial Q494.Eta

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def sunHeckeTrace (p : ℕ) [Fact p.Prime] (z : ℂ) : ℂ :=
  ∑ i, traceRoot p (sunH sunU) (hecke p i) z

noncomputable def sunHeckeProduct (p : ℕ) [Fact p.Prime] (z : ℂ) : ℂ[X] :=
  ∏ i, (X - C (traceRoot p (sunH sunU) (hecke p i) z))

theorem sun_hecke_trace_product {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) (hn : ¬ (p : ℤ) ∣ 10)
    {g χ : ℤ} (hl : cmLabel g χ) {W : IntMat} (hw : InW10 g W)
    (z : ℂ) (hz : 0 < z.im) :
    sunHeckeTrace p (fracAct W z) = sunHeckeTrace p z ∧
    sunHeckeProduct p (fracAct W z) = sunHeckeProduct p z := by
  have hg : g ∣ 10 := by
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hpos : 0 < g := by
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hs : (χ : ℂ) ≠ 0 := by
    rcases hl with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  have hd : 0 < W.det := by rw [hw.1]; exact hpos
  have hr := (positive_action W z hd hz).1
  have ha := (sun_actual_signs h hl hw z hz).2.2
  have hb (V : IntMat) (hv : InW10 g V) (i : Option (ZMod p)) :
      slashTwo (sunH sunU) V (fracAct (hecke p i) z) =
        (χ : ℂ) * sunH sunU (fracAct (hecke p i) z) := by
    have hdet : 0 < (hecke p i).det := by
      have hpz : 0 < (p : ℤ) := by exact_mod_cast hp.out.pos
      cases i <;> simp [hecke, Matrix.det_fin_two, hpz, hp.out.pos]
    exact (sun_actual_signs h hl hv _ (positive_action _ z hdet hz).2).2.2
  exact ⟨hecke_trace_invariant hn hg hpos.ne' hw _ z _ hs hr ha hb,
    product_invariant hn hg hpos.ne' hw _ z _ hs hr ha hb⟩

theorem sun_hecke_invariant {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) (hn : ¬ (p : ℤ) ∣ 10)
    {g χ : ℤ} (hl : cmLabel g χ) {W : IntMat} (hw : InW10 g W)
    (z : ℂ) (hz : 0 < z.im) :
    sunHeckeTrace p (fracAct W z) = sunHeckeTrace p z ∧
    ∀ j, (sunHeckeProduct p (fracAct W z)).coeff j = (sunHeckeProduct p z).coeff j := by
  obtain ⟨ht,hp'⟩ := sun_hecke_trace_product h hn hl hw z hz
  exact ⟨ht, fun j => congrArg (fun P : ℂ[X] => P.coeff j) hp'⟩

end Q494.Modular
