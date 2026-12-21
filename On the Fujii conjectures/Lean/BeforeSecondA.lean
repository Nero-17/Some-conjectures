import CountCertificate

namespace FujiiPaper.PrimeBits
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem part26926 : Segment 26926 32768 0 (-15) 0 :=
  count_segment% 26926 32768 0

private theorem part59694 : Segment 59694 32768 (-15) (-21) 0 :=
  count_segment% 59694 32768 15

private theorem part92462 : Segment 92462 32768 (-21) (-53) 0 :=
  count_segment% 92462 32768 21

private theorem part125230 : Segment 125230 32768 (-53) (-39) 0 :=
  count_segment% 125230 32768 53

private theorem part157998 : Segment 157998 32768 (-39) (-37) 0 :=
  count_segment% 157998 32768 39

private theorem part190766 : Segment 190766 32768 (-37) (-48) 0 :=
  count_segment% 190766 32768 37

private theorem part223534 : Segment 223534 32768 (-48) (-47) 0 :=
  count_segment% 223534 32768 48

private theorem part256302 : Segment 256302 32768 (-47) (-47) 0 :=
  count_segment% 256302 32768 47

private theorem part289070 : Segment 289070 32768 (-47) (-70) 0 :=
  count_segment% 289070 32768 47

private theorem join26926_92462 : Segment 26926 65536 0 (-21) 0 :=
  @Segment.join 26926 32768 32768 0 (-15) (-21) 0 0 part26926 part59694

private theorem join92462_157998 : Segment 92462 65536 (-21) (-39) 0 :=
  @Segment.join 92462 32768 32768 (-21) (-53) (-39) 0 0 part92462 part125230

private theorem join26926_157998 : Segment 26926 131072 0 (-39) 0 :=
  @Segment.join 26926 65536 65536 0 (-21) (-39) 0 0 join26926_92462 join92462_157998

private theorem join157998_223534 : Segment 157998 65536 (-39) (-48) 0 :=
  @Segment.join 157998 32768 32768 (-39) (-37) (-48) 0 0 part157998 part190766

private theorem join256302_321838 : Segment 256302 65536 (-47) (-70) 0 :=
  @Segment.join 256302 32768 32768 (-47) (-47) (-70) 0 0 part256302 part289070

private theorem join223534_321838 : Segment 223534 98304 (-48) (-70) 0 :=
  @Segment.join 223534 32768 65536 (-48) (-47) (-70) 0 0 part223534 join256302_321838

private theorem join157998_321838 : Segment 157998 163840 (-39) (-70) 0 :=
  @Segment.join 157998 65536 98304 (-39) (-48) (-70) 0 0 join157998_223534 join223534_321838

private theorem join26926_321838 : Segment 26926 294912 0 (-70) 0 :=
  @Segment.join 26926 131072 163840 0 (-39) (-70) 0 0 join26926_157998 join157998_321838

theorem checked_26926_321838 : Segment 26926 294912 0 (-70) 0 := join26926_321838

end FujiiPaper.PrimeBits
