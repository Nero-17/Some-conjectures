import Q494.SunLaws
import Q494.ModularLevel
import Q494.EtaCMJoin

namespace Q494.Modular
open Q494.Eta
noncomputable section

def principalProduct (y z : ℂ) : ℂ :=
  (y-actualX (3*z))*(y-actualX (z/3))*
    (y-actualX ((z+1)/3))*(y-actualX ((z+2)/3))

theorem principalProduct_eq (y z : ℂ) :
    principalProduct y z = ∏ i : Option (ZMod 3), (y-actualX (fracAct (hecke 3 i) z)) := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [Fintype.prod_option, hu]
  have ht : (2 : ZMod 3).val = 2 := by decide
  have h1 : (ZMod.cast (1 : ZMod 3) : ℂ) = 1 := by
    change (((1 : ZMod 3).val : ℕ) : ℂ) = 1
    rw [show (1 : ZMod 3).val = 1 by decide, Nat.cast_one]
  have h2 : (ZMod.cast (2 : ZMod 3) : ℂ) = 2 := by
    change (((2 : ZMod 3).val : ℕ) : ℂ) = 2
    rw [ht]
    norm_num
  norm_num [principalProduct, fracAct, rowValue, hecke, ht, h1, h2,
    show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
    show (1 : ZMod 3) ≠ 2 by decide, mul_assoc]

theorem principalProduct_invariant {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) {g χ : ℤ} (hl : cmLabel g χ)
    {M : IntMat} (hm : InW10 g M) (y z : ℂ) (hz : 0 < z.im) :
    principalProduct y (fracAct M z) = principalProduct y z := by
  have hg : g ∣ 10 ∧ 0 < g := by
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hr := (positive_action M z (by rw [hm.1]; exact hg.2) hz).1
  obtain ⟨σ,hσ⟩ := hecke_permutation (p := 3) (by decide) hg.1 hm
  rw [principalProduct_eq, principalProduct_eq]
  refine Eq.trans ?_ (Equiv.prod_comp σ (fun i => y-actualX (fracAct (hecke 3 i) z)))
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨W,hw,eq⟩ := hσ i
  have hd : 0 < (hecke 3 (σ i)).det := by
    cases σ i <;> norm_num [hecke, Matrix.det_fin_two]
  have hj := positive_action (hecke 3 (σ i)) z hd hz
  rw [← fracAct_mul _ M z hr, eq, fracAct_mul W _ z hj.1,
    sun_actual_invariant h hl hw _ hj.2]

end
end Q494.Modular
