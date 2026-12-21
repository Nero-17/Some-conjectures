import CountCertificate

namespace FujiiPaper.PrimeBits
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem part2993178 : Segment 2993178 6821 (-224) (-249) 0 :=
  count_segment% 2993178 6821 224

theorem checked_2993178_2999999 : Segment 2993178 6821 (-224) (-249) 0 := part2993178

end FujiiPaper.PrimeBits
