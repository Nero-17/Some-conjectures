import Q494.T1SplitCMJoin

namespace Q494.Modular

theorem split50_coset {p : ℕ} (hp : p.Prime) (h : 7 < p)
    {g c x y : ℤ} (hg : g ∣ 10) (hc : g*c = 30)
    (hr : (p : ℤ) = g*x^2 + c*y^2) :
    ∃ i : ZMod p, ∃ W, InW10 g W ∧
      cmMatrix g x y = W * hecke p (some i) ∧
      rowValue (hecke p (some i)) 1 (cmRadical/10) = (p : ℂ) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,_,j,b,d,hj,hjp,_,_,hw,hf⟩ := cm_factorization hp h hg hc hr
  have hi : hecke p (some (j.toNat : ZMod p)) = cmHeckeRep p j := by
    have lt : j.toNat < p := by omega
    simp [hecke, cmHeckeRep, ZMod.val_natCast, Nat.mod_eq_of_lt lt, Int.toNat_of_nonneg hj]
  refine ⟨j.toNat, _, hw, ?_, ?_⟩
  · rw [hi]
    exact hf
  · rw [hi]
    simp [rowValue, cmHeckeRep]

end Q494.Modular
