import CountCertificate

namespace FujiiPaper.PrimeBits
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem part321838 : Segment 321838 32768 (-70) (-75) 0 :=
  count_segment% 321838 32768 70

private theorem part354606 : Segment 354606 32768 (-75) (-44) 0 :=
  count_segment% 354606 32768 75

private theorem part387374 : Segment 387374 32768 (-44) (-79) 0 :=
  count_segment% 387374 32768 44

private theorem part420142 : Segment 420142 32768 (-79) (-57) 0 :=
  count_segment% 420142 32768 79

private theorem part452910 : Segment 452910 32768 (-57) (-99) 0 :=
  count_segment% 452910 32768 57

private theorem part485678 : Segment 485678 32768 (-99) (-73) 0 :=
  count_segment% 485678 32768 99

private theorem part518446 : Segment 518446 32768 (-73) (-60) 0 :=
  count_segment% 518446 32768 73

private theorem part551214 : Segment 551214 32768 (-60) (-48) 0 :=
  count_segment% 551214 32768 60

private theorem part583982 : Segment 583982 32768 (-48) (-2) 0 :=
  count_segment% 583982 32768 48

private theorem part616750 : Segment 616750 18 (-2) (-1) 0 :=
  count_segment% 616750 18 2

private theorem join321838_387374 : Segment 321838 65536 (-70) (-44) 0 :=
  @Segment.join 321838 32768 32768 (-70) (-75) (-44) 0 0 part321838 part354606

private theorem join420142_485678 : Segment 420142 65536 (-79) (-99) 0 :=
  @Segment.join 420142 32768 32768 (-79) (-57) (-99) 0 0 part420142 part452910

private theorem join387374_485678 : Segment 387374 98304 (-44) (-99) 0 :=
  @Segment.join 387374 32768 65536 (-44) (-79) (-99) 0 0 part387374 join420142_485678

private theorem join321838_485678 : Segment 321838 163840 (-70) (-99) 0 :=
  @Segment.join 321838 65536 98304 (-70) (-44) (-99) 0 0 join321838_387374 join387374_485678

private theorem join485678_551214 : Segment 485678 65536 (-99) (-60) 0 :=
  @Segment.join 485678 32768 32768 (-99) (-73) (-60) 0 0 part485678 part518446

private theorem join583982_616768 : Segment 583982 32786 (-48) (-1) 0 :=
  @Segment.join 583982 32768 18 (-48) (-2) (-1) 0 0 part583982 part616750

private theorem join551214_616768 : Segment 551214 65554 (-60) (-1) 0 :=
  @Segment.join 551214 32768 32786 (-60) (-48) (-1) 0 0 part551214 join583982_616768

private theorem join485678_616768 : Segment 485678 131090 (-99) (-1) 0 :=
  @Segment.join 485678 65536 65554 (-99) (-60) (-1) 0 0 join485678_551214 join551214_616768

private theorem join321838_616768 : Segment 321838 294930 (-70) (-1) 0 :=
  @Segment.join 321838 163840 131090 (-70) (-99) (-1) 0 0 join321838_485678 join485678_616768

theorem checked_321838_616768 : Segment 321838 294930 (-70) (-1) 0 := join321838_616768

end FujiiPaper.PrimeBits
