import CountCertificate

namespace FujiiPaper.PrimeBits
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem part633882 : Segment 633882 32768 0 (-28) 0 :=
  count_segment% 633882 32768 0

private theorem part666650 : Segment 666650 32768 (-28) (-50) 0 :=
  count_segment% 666650 32768 28

private theorem part699418 : Segment 699418 32768 (-50) (-69) 0 :=
  count_segment% 699418 32768 50

private theorem part732186 : Segment 732186 32768 (-69) (-121) 0 :=
  count_segment% 732186 32768 69

private theorem part764954 : Segment 764954 32768 (-121) (-114) 0 :=
  count_segment% 764954 32768 121

private theorem part797722 : Segment 797722 32768 (-114) (-94) 0 :=
  count_segment% 797722 32768 114

private theorem part830490 : Segment 830490 32768 (-94) (-77) 0 :=
  count_segment% 830490 32768 94

private theorem part863258 : Segment 863258 32768 (-77) (-105) 0 :=
  count_segment% 863258 32768 77

private theorem part896026 : Segment 896026 32768 (-105) (-116) 0 :=
  count_segment% 896026 32768 105

private theorem part928794 : Segment 928794 32768 (-116) (-106) 0 :=
  count_segment% 928794 32768 116

private theorem part961562 : Segment 961562 32768 (-106) (-130) 0 :=
  count_segment% 961562 32768 106

private theorem part994330 : Segment 994330 32768 (-130) (-104) 0 :=
  count_segment% 994330 32768 130

private theorem join666650_732186 : Segment 666650 65536 (-28) (-69) 0 :=
  @Segment.join 666650 32768 32768 (-28) (-50) (-69) 0 0 part666650 part699418

private theorem join633882_732186 : Segment 633882 98304 0 (-69) 0 :=
  @Segment.join 633882 32768 65536 0 (-28) (-69) 0 0 part633882 join666650_732186

private theorem join764954_830490 : Segment 764954 65536 (-121) (-94) 0 :=
  @Segment.join 764954 32768 32768 (-121) (-114) (-94) 0 0 part764954 part797722

private theorem join732186_830490 : Segment 732186 98304 (-69) (-94) 0 :=
  @Segment.join 732186 32768 65536 (-69) (-121) (-94) 0 0 part732186 join764954_830490

private theorem join633882_830490 : Segment 633882 196608 0 (-94) 0 :=
  @Segment.join 633882 98304 98304 0 (-69) (-94) 0 0 join633882_732186 join732186_830490

private theorem join863258_928794 : Segment 863258 65536 (-77) (-116) 0 :=
  @Segment.join 863258 32768 32768 (-77) (-105) (-116) 0 0 part863258 part896026

private theorem join830490_928794 : Segment 830490 98304 (-94) (-116) 0 :=
  @Segment.join 830490 32768 65536 (-94) (-77) (-116) 0 0 part830490 join863258_928794

private theorem join961562_1027098 : Segment 961562 65536 (-106) (-104) 0 :=
  @Segment.join 961562 32768 32768 (-106) (-130) (-104) 0 0 part961562 part994330

private theorem join928794_1027098 : Segment 928794 98304 (-116) (-104) 0 :=
  @Segment.join 928794 32768 65536 (-116) (-106) (-104) 0 0 part928794 join961562_1027098

private theorem join830490_1027098 : Segment 830490 196608 (-94) (-104) 0 :=
  @Segment.join 830490 98304 98304 (-94) (-116) (-104) 0 0 join830490_928794 join928794_1027098

private theorem join633882_1027098 : Segment 633882 393216 0 (-104) 0 :=
  @Segment.join 633882 196608 196608 0 (-94) (-104) 0 0 join633882_830490 join830490_1027098

theorem checked_633882_1027098 : Segment 633882 393216 0 (-104) 0 := join633882_1027098

end FujiiPaper.PrimeBits
