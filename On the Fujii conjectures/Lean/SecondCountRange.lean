import CountCertificate

namespace FujiiPaper.PrimeBits
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem part616768 : Segment 616768 17114 (-1) 0 11612 :=
  count_segment% 616768 17114 1

theorem checked_616768_633882 : Segment 616768 17114 (-1) 0 11612 := part616768

end FujiiPaper.PrimeBits
