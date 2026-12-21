import FirstCountRange
import BeforeSecondA
import BeforeSecondB
import SecondCountRange
import AfterSecondA
import AfterSecondB
import AfterSecondC
import AfterSecondD
import AfterSecondE
import AfterSecondF
import AfterSecondG

namespace FujiiPaper.PrimeBits

private theorem range_26926_616768 : Segment 26926 589842 0 (-1) 0 :=
  @Segment.join 26926 294912 294930 0 (-70) (-1) 0 0 checked_26926_321838 checked_321838_616768

private theorem range_1027098_1813530 : Segment 1027098 786432 (-104) (-63) 0 :=
  @Segment.join 1027098 393216 393216 (-104) (-105) (-63) 0 0 checked_1027098_1420314 checked_1420314_1813530

private theorem range_633882_1813530 : Segment 633882 1179648 0 (-63) 0 :=
  @Segment.join 633882 393216 786432 0 (-104) (-63) 0 0 checked_633882_1027098 range_1027098_1813530

private theorem range_1813530_2599962 : Segment 1813530 786432 (-63) (-125) 0 :=
  @Segment.join 1813530 393216 393216 (-63) (-98) (-125) 0 0 checked_1813530_2206746 checked_2206746_2599962

private theorem range_2599962_2999999 : Segment 2599962 400037 (-125) (-249) 0 :=
  @Segment.join 2599962 393216 6821 (-125) (-224) (-249) 0 0 checked_2599962_2993178 checked_2993178_2999999

private theorem range_1813530_2999999 : Segment 1813530 1186469 (-63) (-249) 0 :=
  @Segment.join 1813530 786432 400037 (-63) (-125) (-249) 0 0 range_1813530_2599962 range_2599962_2999999

private theorem range_633882_2999999 : Segment 633882 2366117 0 (-249) 0 :=
  @Segment.join 633882 1179648 1186469 0 (-63) (-249) 0 0 range_633882_1813530 range_1813530_2999999

private theorem sign_of_zero_loss {s w n : ℕ} {a b : ℤ} (seg : Segment s w a b 0)
    (hin : modFourLead s = a) (lo : s < n) (hi : n ≤ s+w) : modFourLead n ≤ -1 := by
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (seg hin).2
    (n-(s+1)) (Finset.mem_range.mpr (by omega))
  rw [show s+1+(n-(s+1)) = n by omega,countDeficit] at z
  omega

theorem checked_count_window : CountWindowBounds := by
  have lead₁ := (first_exception_segment first_exception_incoming).1
  have lead₂ := (range_26926_616768 lead₁).1
  have lead₃ := (checked_616768_633882 lead₂).1
  constructor
  · intro n hlo hu h₁ h₂
    change n ∉ Finset.Ico 26833 26927 at h₁
    change n ∉ Finset.Ico 616769 633883 at h₂
    simp only [Finset.mem_Ico] at h₁ h₂
    by_cases first : n < 26833
    · exact before_first_exception_sign hlo first
    by_cases mid : n < 616769
    · exact sign_of_zero_loss range_26926_616768 lead₁ (by omega) (by omega)
    · exact sign_of_zero_loss range_633882_2999999 lead₃ (by omega) (by omega)
  · exact first_exception_deficit.le
  · have h := (checked_616768_633882 lead₂).2
    rw [secondExceptionCells,Finset.sum_Ico_eq_sum_range]
    exact h.le.trans (by decide : 11612 ≤ 12000)

theorem checked_second_deficit : ∑ n ∈ secondExceptionCells, countDeficit n = 11612 := by
  have lead₁ := (first_exception_segment first_exception_incoming).1
  have lead₂ := (range_26926_616768 lead₁).1
  rw [secondExceptionCells,Finset.sum_Ico_eq_sum_range]
  exact (checked_616768_633882 lead₂).2

end FujiiPaper.PrimeBits

namespace FujiiPaper

theorem first_order_negative_to_million (kernel : MellinFamily) {a X : ℝ}
    (ha : 10 ≤ a) (ha' : a ≤ 45) (hx : 0 < X) (hi : X ≤ 1000000) :
    race kernel a 1 X < 0 :=
  first_order_negative_to_million_of_counts kernel PrimeBits.checked_count_window ha ha' hx hi

end FujiiPaper
