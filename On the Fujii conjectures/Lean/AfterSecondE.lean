import CountCertificate

namespace FujiiPaper.PrimeBits
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem part2206746 : Segment 2206746 32768 (-98) (-110) 0 :=
  count_segment% 2206746 32768 98

private theorem part2239514 : Segment 2239514 32768 (-110) (-122) 0 :=
  count_segment% 2239514 32768 110

private theorem part2272282 : Segment 2272282 32768 (-122) (-158) 0 :=
  count_segment% 2272282 32768 122

private theorem part2305050 : Segment 2305050 32768 (-158) (-157) 0 :=
  count_segment% 2305050 32768 158

private theorem part2337818 : Segment 2337818 32768 (-157) (-177) 0 :=
  count_segment% 2337818 32768 157

private theorem part2370586 : Segment 2370586 32768 (-177) (-184) 0 :=
  count_segment% 2370586 32768 177

private theorem part2403354 : Segment 2403354 32768 (-184) (-201) 0 :=
  count_segment% 2403354 32768 184

private theorem part2436122 : Segment 2436122 32768 (-201) (-202) 0 :=
  count_segment% 2436122 32768 201

private theorem part2468890 : Segment 2468890 32768 (-202) (-211) 0 :=
  count_segment% 2468890 32768 202

private theorem part2501658 : Segment 2501658 32768 (-211) (-133) 0 :=
  count_segment% 2501658 32768 211

private theorem part2534426 : Segment 2534426 32768 (-133) (-140) 0 :=
  count_segment% 2534426 32768 133

private theorem part2567194 : Segment 2567194 32768 (-140) (-125) 0 :=
  count_segment% 2567194 32768 140

private theorem join2239514_2305050 : Segment 2239514 65536 (-110) (-158) 0 :=
  @Segment.join 2239514 32768 32768 (-110) (-122) (-158) 0 0 part2239514 part2272282

private theorem join2206746_2305050 : Segment 2206746 98304 (-98) (-158) 0 :=
  @Segment.join 2206746 32768 65536 (-98) (-110) (-158) 0 0 part2206746 join2239514_2305050

private theorem join2337818_2403354 : Segment 2337818 65536 (-157) (-184) 0 :=
  @Segment.join 2337818 32768 32768 (-157) (-177) (-184) 0 0 part2337818 part2370586

private theorem join2305050_2403354 : Segment 2305050 98304 (-158) (-184) 0 :=
  @Segment.join 2305050 32768 65536 (-158) (-157) (-184) 0 0 part2305050 join2337818_2403354

private theorem join2206746_2403354 : Segment 2206746 196608 (-98) (-184) 0 :=
  @Segment.join 2206746 98304 98304 (-98) (-158) (-184) 0 0 join2206746_2305050 join2305050_2403354

private theorem join2436122_2501658 : Segment 2436122 65536 (-201) (-211) 0 :=
  @Segment.join 2436122 32768 32768 (-201) (-202) (-211) 0 0 part2436122 part2468890

private theorem join2403354_2501658 : Segment 2403354 98304 (-184) (-211) 0 :=
  @Segment.join 2403354 32768 65536 (-184) (-201) (-211) 0 0 part2403354 join2436122_2501658

private theorem join2534426_2599962 : Segment 2534426 65536 (-133) (-125) 0 :=
  @Segment.join 2534426 32768 32768 (-133) (-140) (-125) 0 0 part2534426 part2567194

private theorem join2501658_2599962 : Segment 2501658 98304 (-211) (-125) 0 :=
  @Segment.join 2501658 32768 65536 (-211) (-133) (-125) 0 0 part2501658 join2534426_2599962

private theorem join2403354_2599962 : Segment 2403354 196608 (-184) (-125) 0 :=
  @Segment.join 2403354 98304 98304 (-184) (-211) (-125) 0 0 join2403354_2501658 join2501658_2599962

private theorem join2206746_2599962 : Segment 2206746 393216 (-98) (-125) 0 :=
  @Segment.join 2206746 196608 196608 (-98) (-184) (-125) 0 0 join2206746_2403354 join2403354_2599962

theorem checked_2206746_2599962 : Segment 2206746 393216 (-98) (-125) 0 := join2206746_2599962

end FujiiPaper.PrimeBits
