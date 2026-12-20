import Q494.ModularLevel
import Q494.InertClear
import Q494.SunLaws

namespace Q494.Modular
open Q494.Eta

theorem inertClear_invariant (k : ℕ) (N D : ℂ → ℂ) (d : ℕ) (W : IntMat) (z : ℂ)
    (σ : Equiv.Perm (Option (ZMod 31))) (a : ℂ)
    (hX : actualX (fracAct W z) = actualX z)
    (hD : D (fracAct W z)^k = a * D z^k)
    (hσ : ∀ i, a * slashEven k N (hecke 31 i) (fracAct W z) =
      slashEven k N (hecke 31 (σ i)) z) :
    inertClear k N D d (fracAct W z) = inertClear k N D d z := by
  unfold inertClear
  rw [hX, pow_mul (D (fracAct W z)), hD, mul_pow, pow_mul (D z),
    ← inertSym_scale k N d (fracAct W z) z a σ hσ]
  ring

end Q494.Modular

namespace Q494.Modular
open Q494.Eta

theorem inertClear_modular {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) (k : ℕ) (N D : ℂ → ℂ) (d : ℕ)
    {g χ : ℤ} (hl : cmLabel g χ) {W : IntMat} (hw : InW10 g W)
    (z : ℂ) (hz : 0 < z.im)
    (hD : D (fracAct W z)^k = ((W.det : ℂ)^k / rowValue W 1 z^(2*k)) * D z^k)
    (hN : ∀ V, InW10 g V → ∀ w : ℂ, 0 < w.im → slashEven k N V w = N w) :
    inertClear k N D d (fracAct W z) = inertClear k N D d z := by
  have hg : g ∣ 10 := by
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hd := (sunU_labels h sunU_two sunU_ten hl hw).1
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨σ,hσ⟩ := hecke_permutation (p := 31) (by norm_num) hg hw
  refine inertClear_invariant k N D d W z σ _ (sun_actual_invariant h hl hw z hz) hD ?_
  intro i
  obtain ⟨V,hV,e⟩ := hσ i
  have hi : 0 < (hecke 31 (σ i)).det := by
    cases σ i <;> norm_num [hecke, Matrix.det_fin_two]
  obtain ⟨hr,hp⟩ := positive_action _ z hi hz
  change slashEven k (slashEven k N (hecke 31 i)) W z = _
  rw [← slashEven_mul k N _ _ _ (positive_action W z hd hz).1, e,
    slashEven_mul k N _ _ _ hr]
  exact congrArg (fun x : ℂ => ((hecke 31 (σ i)).det : ℂ)^k / rowValue (hecke 31 (σ i)) 1 z^(2*k) * x) (hN V hV _ hp)

end Q494.Modular

