import Q494.T1SplitJoin
import Q494.ModularLevel
import Q494.ModularReduction

namespace Q494.Modular
open Polynomial
noncomputable section

def cmLabel (g χ : ℤ) : Prop :=
  (g = 1 ∧ χ = 1) ∨ (g = 2 ∧ χ = 1) ∨ (g = 10 ∧ χ = -1) ∨ (g = 5 ∧ χ = -1)

def cmSignLaw (p : ℕ) (H : ℂ → ℂ) : Prop :=
  ∀ g χ : ℤ, cmLabel g χ → ∀ W, InW10 g W → ∀ i : Option (ZMod p),
    slashTwo H W (fracAct (hecke p i) (cmRadical/10)) =
      (χ : ℂ) * H (fracAct (hecke p i) (cmRadical/10))

theorem cm_actual_root {p : ℕ} (hp : p.Prime) (h : 7 < p)
    {g c x y χ : ℤ} (hc : g*c = 30) (he : (p : ℤ) = g*x^2 + c*y^2)
    (hl : cmLabel g χ) (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0)
    (hs : cmSignLaw p H) :
    ∃ i : Option (ZMod p), traceRoot p H (hecke p i) (cmRadical/10) =
      (χ : ℂ) * ((g : ℂ)*(x : ℂ)^2 - (c : ℂ)*(y : ℂ)^2 + 2*(x : ℂ)*(y : ℂ)*cmRadical) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hg : g ∣ 10 := by
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hs2 : (χ : ℂ)^2 = 1 := by
    rcases hl with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  obtain ⟨_,_,j,b,d,hj,hjp,_,_,hw,hf⟩ := cm_factorization hp h hg hc he
  let i := some (j.toNat : ZMod p)
  have hi : hecke p i = cmHeckeRep p j := by
    have lt : j.toNat < p := by omega
    simp [i, hecke, cmHeckeRep, ZMod.val_natCast, Nat.mod_eq_of_lt lt, Int.toNat_of_nonneg hj]
  rw [← hi] at hf
  have hn : (g : ℂ) ≠ 0 := by
    have nz : g ≠ 0 := by intro e; rw [e,zero_mul] at hc; contradiction
    exact_mod_cast nz
  have pn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr : rowValue (hecke p i) 1 (cmRadical/10) ≠ 0 := by
    rw [hi]
    simpa [rowValue,cmHeckeRep] using pn
  have hd : ((cmMatrix g x y).det : ℂ) = (g : ℂ)*(p : ℂ) := by
    rw [cmMatrix_det_general hc he]; push_cast <;> rfl
  have hnorm : (g : ℂ)^2*(x : ℂ)^2 + 30*(y : ℂ)^2 ≠ 0 := by
    rw [cmMatrix_det] at hd
    push_cast at hd
    rw [hd]; exact mul_ne_zero hn pn
  have hrow : rowValue (cmMatrix g x y) 1 (cmRadical/10) =
      (g : ℂ)*(x : ℂ) + (y : ℂ)*cmRadical := by simp [rowValue,cmMatrix]; ring
  have hz : rowValue (cmMatrix g x y) 1 (cmRadical/10) ≠ 0 := by
    rw [hrow]
    intro e
    apply hnorm
    linear_combination ((g : ℂ)*(x : ℂ) - (y : ℂ)*cmRadical)*e + (y : ℂ)^2*cmRadical_sq
  have hfix : fracAct (cmMatrix g x y) (cmRadical/10) = cmRadical/10 := by
    unfold fracAct
    rw [hrow]
    have t := cm_fixed_at_tau (g : ℂ) (x : ℂ) (y : ℂ) hnorm
    convert t using 2 <;> (try simp [rowValue,cmMatrix]) <;> ring
  refine ⟨i, ?_⟩
  rw [traceRoot_fixed p g H _ _ _ _ _ hf hr (hs g χ hl _ hw i) hs2 hfix hd hz hn pn hh,
    hrow]
  have hgc : (g : ℂ)*(c : ℂ) = 30 := by exact_mod_cast hc
  apply (div_eq_iff hn).mpr
  linear_combination (χ : ℂ)*(y : ℂ)^2*cmRadical_sq + (χ : ℂ)*(y : ℂ)^2*hgc

end
end Q494.Modular
