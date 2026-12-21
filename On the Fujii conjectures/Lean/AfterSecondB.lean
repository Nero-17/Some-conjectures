import CountCertificate

namespace FujiiPaper.PrimeBits
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem part1027098 : Segment 1027098 32768 (-104) (-116) 0 :=
  count_segment% 1027098 32768 104

private theorem part1059866 : Segment 1059866 32768 (-116) (-74) 0 :=
  count_segment% 1059866 32768 116

private theorem part1092634 : Segment 1092634 32768 (-74) (-63) 0 :=
  count_segment% 1092634 32768 74

private theorem part1125402 : Segment 1125402 32768 (-63) (-82) 0 :=
  count_segment% 1125402 32768 63

private theorem part1158170 : Segment 1158170 32768 (-82) (-78) 0 :=
  count_segment% 1158170 32768 82

private theorem part1190938 : Segment 1190938 32768 (-78) (-82) 0 :=
  count_segment% 1190938 32768 78

private theorem part1223706 : Segment 1223706 32768 (-82) (-87) 0 :=
  count_segment% 1223706 32768 82

private theorem part1256474 : Segment 1256474 32768 (-87) (-97) 0 :=
  count_segment% 1256474 32768 87

private theorem part1289242 : Segment 1289242 32768 (-97) (-106) 0 :=
  count_segment% 1289242 32768 97

private theorem part1322010 : Segment 1322010 32768 (-106) (-90) 0 :=
  count_segment% 1322010 32768 106

private theorem part1354778 : Segment 1354778 32768 (-90) (-120) 0 :=
  count_segment% 1354778 32768 90

private theorem part1387546 : Segment 1387546 32768 (-120) (-105) 0 :=
  count_segment% 1387546 32768 120

private theorem join1059866_1125402 : Segment 1059866 65536 (-116) (-63) 0 :=
  @Segment.join 1059866 32768 32768 (-116) (-74) (-63) 0 0 part1059866 part1092634

private theorem join1027098_1125402 : Segment 1027098 98304 (-104) (-63) 0 :=
  @Segment.join 1027098 32768 65536 (-104) (-116) (-63) 0 0 part1027098 join1059866_1125402

private theorem join1158170_1223706 : Segment 1158170 65536 (-82) (-82) 0 :=
  @Segment.join 1158170 32768 32768 (-82) (-78) (-82) 0 0 part1158170 part1190938

private theorem join1125402_1223706 : Segment 1125402 98304 (-63) (-82) 0 :=
  @Segment.join 1125402 32768 65536 (-63) (-82) (-82) 0 0 part1125402 join1158170_1223706

private theorem join1027098_1223706 : Segment 1027098 196608 (-104) (-82) 0 :=
  @Segment.join 1027098 98304 98304 (-104) (-63) (-82) 0 0 join1027098_1125402 join1125402_1223706

private theorem join1256474_1322010 : Segment 1256474 65536 (-87) (-106) 0 :=
  @Segment.join 1256474 32768 32768 (-87) (-97) (-106) 0 0 part1256474 part1289242

private theorem join1223706_1322010 : Segment 1223706 98304 (-82) (-106) 0 :=
  @Segment.join 1223706 32768 65536 (-82) (-87) (-106) 0 0 part1223706 join1256474_1322010

private theorem join1354778_1420314 : Segment 1354778 65536 (-90) (-105) 0 :=
  @Segment.join 1354778 32768 32768 (-90) (-120) (-105) 0 0 part1354778 part1387546

private theorem join1322010_1420314 : Segment 1322010 98304 (-106) (-105) 0 :=
  @Segment.join 1322010 32768 65536 (-106) (-90) (-105) 0 0 part1322010 join1354778_1420314

private theorem join1223706_1420314 : Segment 1223706 196608 (-82) (-105) 0 :=
  @Segment.join 1223706 98304 98304 (-82) (-106) (-105) 0 0 join1223706_1322010 join1322010_1420314

private theorem join1027098_1420314 : Segment 1027098 393216 (-104) (-105) 0 :=
  @Segment.join 1027098 196608 196608 (-104) (-82) (-105) 0 0 join1027098_1223706 join1223706_1420314

theorem checked_1027098_1420314 : Segment 1027098 393216 (-104) (-105) 0 := join1027098_1420314

end FujiiPaper.PrimeBits
