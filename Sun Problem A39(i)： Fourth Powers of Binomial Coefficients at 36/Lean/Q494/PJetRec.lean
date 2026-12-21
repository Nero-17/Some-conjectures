import Q494.PJetSum
import Q494.PJetCancel
import Q494.PCert

namespace Q494

noncomputable def franelPair (n : ℕ) : FJet := ⟨(franelFourth n : ℚ), franelG n⟩

theorem jet_recurrence (n : ℕ) :
    jetX (n+2)^3 * franelPair (n+2) -
      2*(2*jetX (n+2)-1)*(3*jetX (n+2)^2-3*jetX (n+2)+1) *
        franelPair (n+1) -
      4*(jetX (n+2)-1)*(4*jetX (n+2)-5)*(4*jetX (n+2)-3) *
        franelPair n = 0 := by
  have h1 : jetX (n+2)-1 = jetX (n+1) := by rw [jetX_succ (n+1), add_sub_cancel_right]
  have h2 : jetX (n+1)-1 = jetX n := by rw [jetX_succ, add_sub_cancel_right]
  have h := franelP_sum (jetX (n+2)) (n+2)
    (jetChoose (jetX (n+2))) (jetChoose (jetX (n+1))) (jetChoose (jetX n))
    (fun j _ => jet_step _ j)
    (fun j _ => by simpa only [h1] using jet_down (jetX (n+2)) j)
    (fun j _ => by
      rw [show jetX (n+2)-j-1 = jetX (n+2)-1-j by ring, h1]
      simpa only [h2] using jet_down (jetX (n+1)) j)
  rw [jet_sum (n+2) (n+2) le_rfl, jet_sum (n+1) (n+2) (by omega),
    jet_sum n (n+2) (by omega), mul_pow _ (jetChoose _ _) 4,
    jet_excess (n+2) (n+2+1) (by omega), mul_zero, zero_mul] at h
  exact jet_cancel n _ h

set_option maxHeartbeats 1200000 in
theorem franelG_recurrence (n : ℕ) :
    ((n : ℚ)+2)^3 * franelG (n+2) + 3*((n : ℚ)+2)^2 * franelFourth (n+2) -
      2*(2*((n : ℚ)+2)-1)*(3*((n : ℚ)+2)^2-3*((n : ℚ)+2)+1) * franelG (n+1) -
      2*(18*((n : ℚ)+2)^2-18*((n : ℚ)+2)+5) * franelFourth (n+1) -
      4*((n : ℚ)+1)*(4*((n : ℚ)+2)-5)*(4*((n : ℚ)+2)-3)*franelG n -
      4*(48*((n : ℚ)+2)^2-96*((n : ℚ)+2)+47)*franelFourth n = 0 := by
  have h := congrArg (fun a : FJet => a.snd) (jet_recurrence n)
  have hs (a b : FJet) : (a*b).snd = a.fst*b.snd + a.snd*b.fst := rfl
  rw [show (5 : FJet) = 4+1 by norm_num, show (4 : FJet) = 3+1 by norm_num,
    show (3 : FJet) = 2+1 by norm_num, show (2 : FJet) = 1+1 by norm_num] at h
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_one,
    TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_mul, hs, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.snd_sub] at h
  norm_num [franelPair, jetX, pow_succ, hs, smul_eq_mul] at h
  linear_combination h

theorem franelG_initial : franelG 0 = 0 ∧ franelG 1 = 4 := by
  norm_num [franelG, Finset.sum_range_succ, harmonic]

end Q494
