import CountBlocks

namespace FujiiPaper.PrimeBits
set_option maxRecDepth 30000
set_option maxHeartbeats 0

local macro "check_block " s:num w:num b:num : term =>
  `(segment_of_literal (bound := $b) (word := sieve_word% $s $w $b)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel))

private theorem b462 : Segment 462 1024 0 (-6) 0 := check_block 462 1024 38
private theorem b1486 : Segment 1486 1024 (-6) (-7) 0 := check_block 1486 1024 50
private theorem b2510 : Segment 2510 1024 (-7) (-7) 0 := check_block 2510 1024 59
private theorem b3534 : Segment 3534 1024 (-7) (-8) 0 := check_block 3534 1024 67
private theorem b4558 : Segment 4558 1024 (-8) (-14) 0 := check_block 4558 1024 74
private theorem b5582 : Segment 5582 1024 (-14) (-12) 0 := check_block 5582 1024 81
private theorem b6606 : Segment 6606 1024 (-12) (-11) 0 := check_block 6606 1024 87
private theorem b7630 : Segment 7630 1024 (-11) (-6) 0 := check_block 7630 1024 93
private theorem b8654 : Segment 8654 1024 (-6) (-7) 0 := check_block 8654 1024 98
private theorem b9678 : Segment 9678 1024 (-7) (-17) 0 := check_block 9678 1024 103
private theorem b10702 : Segment 10702 1024 (-17) (-18) 0 := check_block 10702 1024 108
private theorem b11726 : Segment 11726 1024 (-18) (-14) 0 := check_block 11726 1024 112
private theorem b12750 : Segment 12750 1024 (-14) (-14) 0 := check_block 12750 1024 117
private theorem b13774 : Segment 13774 1024 (-14) (-15) 0 := check_block 13774 1024 121
private theorem b14798 : Segment 14798 1024 (-15) (-19) 0 := check_block 14798 1024 125
private theorem b15822 : Segment 15822 1024 (-19) (-21) 0 := check_block 15822 1024 129
private theorem b16846 : Segment 16846 1024 (-21) (-29) 0 := check_block 16846 1024 133
private theorem b17870 : Segment 17870 1024 (-29) (-18) 0 := check_block 17870 1024 137
private theorem b18894 : Segment 18894 1024 (-18) (-12) 0 := check_block 18894 1024 141
private theorem b19918 : Segment 19918 1024 (-12) (-12) 0 := check_block 19918 1024 144
private theorem b20942 : Segment 20942 1024 (-12) (-18) 0 := check_block 20942 1024 148
private theorem b21966 : Segment 21966 1024 (-18) (-20) 0 := check_block 21966 1024 151
private theorem b22990 : Segment 22990 1024 (-20) (-13) 0 := check_block 22990 1024 154
private theorem b24014 : Segment 24014 1024 (-13) (-15) 0 := check_block 24014 1024 158
private theorem b25038 : Segment 25038 1024 (-15) (-9) 0 := check_block 25038 1024 161
private theorem b26062 : Segment 26062 770 (-9) (-1) 0 := check_block 26062 770 163

private theorem j1486_2048 : Segment 1486 2048 (-6) (-7) 0 :=
  @Segment.join 1486 1024 1024 (-6) (-7) (-7) 0 0 b1486 b2510

private theorem j462_3072 : Segment 462 3072 0 (-7) 0 :=
  @Segment.join 462 1024 2048 0 (-6) (-7) 0 0 b462 j1486_2048

private theorem j4558_2048 : Segment 4558 2048 (-8) (-12) 0 :=
  @Segment.join 4558 1024 1024 (-8) (-14) (-12) 0 0 b4558 b5582

private theorem j3534_3072 : Segment 3534 3072 (-7) (-12) 0 :=
  @Segment.join 3534 1024 2048 (-7) (-8) (-12) 0 0 b3534 j4558_2048

private theorem j462_6144 : Segment 462 6144 0 (-12) 0 :=
  @Segment.join 462 3072 3072 0 (-7) (-12) 0 0 j462_3072 j3534_3072

private theorem j7630_2048 : Segment 7630 2048 (-11) (-7) 0 :=
  @Segment.join 7630 1024 1024 (-11) (-6) (-7) 0 0 b7630 b8654

private theorem j6606_3072 : Segment 6606 3072 (-12) (-7) 0 :=
  @Segment.join 6606 1024 2048 (-12) (-11) (-7) 0 0 b6606 j7630_2048

private theorem j9678_2048 : Segment 9678 2048 (-7) (-18) 0 :=
  @Segment.join 9678 1024 1024 (-7) (-17) (-18) 0 0 b9678 b10702

private theorem j11726_2048 : Segment 11726 2048 (-18) (-14) 0 :=
  @Segment.join 11726 1024 1024 (-18) (-14) (-14) 0 0 b11726 b12750

private theorem j9678_4096 : Segment 9678 4096 (-7) (-14) 0 :=
  @Segment.join 9678 2048 2048 (-7) (-18) (-14) 0 0 j9678_2048 j11726_2048

private theorem j6606_7168 : Segment 6606 7168 (-12) (-14) 0 :=
  @Segment.join 6606 3072 4096 (-12) (-7) (-14) 0 0 j6606_3072 j9678_4096

private theorem j462_13312 : Segment 462 13312 0 (-14) 0 :=
  @Segment.join 462 6144 7168 0 (-12) (-14) 0 0 j462_6144 j6606_7168

private theorem j14798_2048 : Segment 14798 2048 (-15) (-21) 0 :=
  @Segment.join 14798 1024 1024 (-15) (-19) (-21) 0 0 b14798 b15822

private theorem j13774_3072 : Segment 13774 3072 (-14) (-21) 0 :=
  @Segment.join 13774 1024 2048 (-14) (-15) (-21) 0 0 b13774 j14798_2048

private theorem j17870_2048 : Segment 17870 2048 (-29) (-12) 0 :=
  @Segment.join 17870 1024 1024 (-29) (-18) (-12) 0 0 b17870 b18894

private theorem j16846_3072 : Segment 16846 3072 (-21) (-12) 0 :=
  @Segment.join 16846 1024 2048 (-21) (-29) (-12) 0 0 b16846 j17870_2048

private theorem j13774_6144 : Segment 13774 6144 (-14) (-12) 0 :=
  @Segment.join 13774 3072 3072 (-14) (-21) (-12) 0 0 j13774_3072 j16846_3072

private theorem j20942_2048 : Segment 20942 2048 (-12) (-20) 0 :=
  @Segment.join 20942 1024 1024 (-12) (-18) (-20) 0 0 b20942 b21966

private theorem j19918_3072 : Segment 19918 3072 (-12) (-20) 0 :=
  @Segment.join 19918 1024 2048 (-12) (-12) (-20) 0 0 b19918 j20942_2048

private theorem j22990_2048 : Segment 22990 2048 (-20) (-15) 0 :=
  @Segment.join 22990 1024 1024 (-20) (-13) (-15) 0 0 b22990 b24014

private theorem j25038_1794 : Segment 25038 1794 (-15) (-1) 0 :=
  @Segment.join 25038 1024 770 (-15) (-9) (-1) 0 0 b25038 b26062

private theorem j22990_3842 : Segment 22990 3842 (-20) (-1) 0 :=
  @Segment.join 22990 2048 1794 (-20) (-15) (-1) 0 0 j22990_2048 j25038_1794

private theorem j19918_6914 : Segment 19918 6914 (-12) (-1) 0 :=
  @Segment.join 19918 3072 3842 (-12) (-20) (-1) 0 0 j19918_3072 j22990_3842

private theorem j13774_13058 : Segment 13774 13058 (-14) (-1) 0 :=
  @Segment.join 13774 6144 6914 (-14) (-12) (-1) 0 0 j13774_6144 j19918_6914

private theorem j462_26370 : Segment 462 26370 0 (-1) 0 :=
  @Segment.join 462 13312 13058 0 (-14) (-1) 0 0 j462_13312 j13774_13058

theorem before_first_exception : Segment 462 26370 0 (-1) 0 := j462_26370

private theorem lead_462 : modFourLead 462 = 0 := by
  have init : Segment 2 460 0 0 8 := check_block 2 460 21
  exact (init (by decide)).1

theorem first_exception_incoming : modFourLead 26832 = -1 :=
  (before_first_exception lead_462).1

theorem before_first_exception_sign {n : ℕ} (hl : 463 ≤ n) (hu : n < 26833) :
    modFourLead n ≤ -1 := by
  have h := (before_first_exception lead_462).2
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
    (n-463) (Finset.mem_range.mpr (by omega))
  rw [show 462+1+(n-463) = n by omega,countDeficit] at z
  omega

theorem first_exception_deficit : ∑ n ∈ firstExceptionCells, countDeficit n = 64 := by
  have h := (first_exception_segment first_exception_incoming).2
  rw [firstExceptionCells, Finset.sum_Ico_eq_sum_range]
  exact h

end FujiiPaper.PrimeBits
