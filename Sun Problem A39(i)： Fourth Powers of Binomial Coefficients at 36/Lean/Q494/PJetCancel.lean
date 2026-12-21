import Q494.PJet

namespace Q494

theorem jet_cancel (n : ℕ) (a : FJet)
    (h : jetX (n+2)^4 * (jetX (n+2)-1)^3 * a = 0) : a = 0 := by
  have cancel (b : FJet) (hb : b.fst ≠ 0) (hba : b * a = 0) : a = 0 := by
    have hf : b.fst * a.fst = 0 := congrArg TrivSqZeroExt.fst hba
    have ha := (mul_eq_zero.mp hf).resolve_left hb
    have hs : b.fst * a.snd = 0 := by
      simpa [ha, smul_eq_mul] using congrArg TrivSqZeroExt.snd hba
    exact TrivSqZeroExt.ext ha ((mul_eq_zero.mp hs).resolve_left hb)
  refine cancel _ ?_ h
  rw [jetX_succ (n+1), add_sub_cancel_right]
  have hn : ((n : ℚ)+1+1)^4 * ((n : ℚ)+1)^3 ≠ 0 := by positivity
  simpa [jetX, pow_succ] using hn

end Q494
