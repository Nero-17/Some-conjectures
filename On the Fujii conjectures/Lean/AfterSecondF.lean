import CountCertificate

namespace FujiiPaper.PrimeBits
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem part2599962 : Segment 2599962 32768 (-125) (-160) 0 :=
  count_segment% 2599962 32768 125

private theorem part2632730 : Segment 2632730 32768 (-160) (-159) 0 :=
  count_segment% 2632730 32768 160

private theorem part2665498 : Segment 2665498 32768 (-159) (-158) 0 :=
  count_segment% 2665498 32768 159

private theorem part2698266 : Segment 2698266 32768 (-158) (-160) 0 :=
  count_segment% 2698266 32768 158

private theorem part2731034 : Segment 2731034 32768 (-160) (-162) 0 :=
  count_segment% 2731034 32768 160

private theorem part2763802 : Segment 2763802 32768 (-162) (-154) 0 :=
  count_segment% 2763802 32768 162

private theorem part2796570 : Segment 2796570 32768 (-154) (-179) 0 :=
  count_segment% 2796570 32768 154

private theorem part2829338 : Segment 2829338 32768 (-179) (-130) 0 :=
  count_segment% 2829338 32768 179

private theorem part2862106 : Segment 2862106 32768 (-130) (-148) 0 :=
  count_segment% 2862106 32768 130

private theorem part2894874 : Segment 2894874 32768 (-148) (-195) 0 :=
  count_segment% 2894874 32768 148

private theorem part2927642 : Segment 2927642 32768 (-195) (-230) 0 :=
  count_segment% 2927642 32768 195

private theorem part2960410 : Segment 2960410 32768 (-230) (-224) 0 :=
  count_segment% 2960410 32768 230

private theorem join2632730_2698266 : Segment 2632730 65536 (-160) (-158) 0 :=
  @Segment.join 2632730 32768 32768 (-160) (-159) (-158) 0 0 part2632730 part2665498

private theorem join2599962_2698266 : Segment 2599962 98304 (-125) (-158) 0 :=
  @Segment.join 2599962 32768 65536 (-125) (-160) (-158) 0 0 part2599962 join2632730_2698266

private theorem join2731034_2796570 : Segment 2731034 65536 (-160) (-154) 0 :=
  @Segment.join 2731034 32768 32768 (-160) (-162) (-154) 0 0 part2731034 part2763802

private theorem join2698266_2796570 : Segment 2698266 98304 (-158) (-154) 0 :=
  @Segment.join 2698266 32768 65536 (-158) (-160) (-154) 0 0 part2698266 join2731034_2796570

private theorem join2599962_2796570 : Segment 2599962 196608 (-125) (-154) 0 :=
  @Segment.join 2599962 98304 98304 (-125) (-158) (-154) 0 0 join2599962_2698266 join2698266_2796570

private theorem join2829338_2894874 : Segment 2829338 65536 (-179) (-148) 0 :=
  @Segment.join 2829338 32768 32768 (-179) (-130) (-148) 0 0 part2829338 part2862106

private theorem join2796570_2894874 : Segment 2796570 98304 (-154) (-148) 0 :=
  @Segment.join 2796570 32768 65536 (-154) (-179) (-148) 0 0 part2796570 join2829338_2894874

private theorem join2927642_2993178 : Segment 2927642 65536 (-195) (-224) 0 :=
  @Segment.join 2927642 32768 32768 (-195) (-230) (-224) 0 0 part2927642 part2960410

private theorem join2894874_2993178 : Segment 2894874 98304 (-148) (-224) 0 :=
  @Segment.join 2894874 32768 65536 (-148) (-195) (-224) 0 0 part2894874 join2927642_2993178

private theorem join2796570_2993178 : Segment 2796570 196608 (-154) (-224) 0 :=
  @Segment.join 2796570 98304 98304 (-154) (-148) (-224) 0 0 join2796570_2894874 join2894874_2993178

private theorem join2599962_2993178 : Segment 2599962 393216 (-125) (-224) 0 :=
  @Segment.join 2599962 196608 196608 (-125) (-154) (-224) 0 0 join2599962_2796570 join2796570_2993178

theorem checked_2599962_2993178 : Segment 2599962 393216 (-125) (-224) 0 := join2599962_2993178

end FujiiPaper.PrimeBits
