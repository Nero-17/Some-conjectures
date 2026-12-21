import CountCertificate

namespace FujiiPaper.PrimeBits
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem part1813530 : Segment 1813530 32768 (-63) (-76) 0 :=
  count_segment% 1813530 32768 63

private theorem part1846298 : Segment 1846298 32768 (-76) (-92) 0 :=
  count_segment% 1846298 32768 76

private theorem part1879066 : Segment 1879066 32768 (-92) (-59) 0 :=
  count_segment% 1879066 32768 92

private theorem part1911834 : Segment 1911834 32768 (-59) (-88) 0 :=
  count_segment% 1911834 32768 59

private theorem part1944602 : Segment 1944602 32768 (-88) (-102) 0 :=
  count_segment% 1944602 32768 88

private theorem part1977370 : Segment 1977370 32768 (-102) (-101) 0 :=
  count_segment% 1977370 32768 102

private theorem part2010138 : Segment 2010138 32768 (-101) (-101) 0 :=
  count_segment% 2010138 32768 101

private theorem part2042906 : Segment 2042906 32768 (-101) (-62) 0 :=
  count_segment% 2042906 32768 101

private theorem part2075674 : Segment 2075674 32768 (-62) (-42) 0 :=
  count_segment% 2075674 32768 62

private theorem part2108442 : Segment 2108442 32768 (-42) (-84) 0 :=
  count_segment% 2108442 32768 42

private theorem part2141210 : Segment 2141210 32768 (-84) (-89) 0 :=
  count_segment% 2141210 32768 84

private theorem part2173978 : Segment 2173978 32768 (-89) (-98) 0 :=
  count_segment% 2173978 32768 89

private theorem join1846298_1911834 : Segment 1846298 65536 (-76) (-59) 0 :=
  @Segment.join 1846298 32768 32768 (-76) (-92) (-59) 0 0 part1846298 part1879066

private theorem join1813530_1911834 : Segment 1813530 98304 (-63) (-59) 0 :=
  @Segment.join 1813530 32768 65536 (-63) (-76) (-59) 0 0 part1813530 join1846298_1911834

private theorem join1944602_2010138 : Segment 1944602 65536 (-88) (-101) 0 :=
  @Segment.join 1944602 32768 32768 (-88) (-102) (-101) 0 0 part1944602 part1977370

private theorem join1911834_2010138 : Segment 1911834 98304 (-59) (-101) 0 :=
  @Segment.join 1911834 32768 65536 (-59) (-88) (-101) 0 0 part1911834 join1944602_2010138

private theorem join1813530_2010138 : Segment 1813530 196608 (-63) (-101) 0 :=
  @Segment.join 1813530 98304 98304 (-63) (-59) (-101) 0 0 join1813530_1911834 join1911834_2010138

private theorem join2042906_2108442 : Segment 2042906 65536 (-101) (-42) 0 :=
  @Segment.join 2042906 32768 32768 (-101) (-62) (-42) 0 0 part2042906 part2075674

private theorem join2010138_2108442 : Segment 2010138 98304 (-101) (-42) 0 :=
  @Segment.join 2010138 32768 65536 (-101) (-101) (-42) 0 0 part2010138 join2042906_2108442

private theorem join2141210_2206746 : Segment 2141210 65536 (-84) (-98) 0 :=
  @Segment.join 2141210 32768 32768 (-84) (-89) (-98) 0 0 part2141210 part2173978

private theorem join2108442_2206746 : Segment 2108442 98304 (-42) (-98) 0 :=
  @Segment.join 2108442 32768 65536 (-42) (-84) (-98) 0 0 part2108442 join2141210_2206746

private theorem join2010138_2206746 : Segment 2010138 196608 (-101) (-98) 0 :=
  @Segment.join 2010138 98304 98304 (-101) (-42) (-98) 0 0 join2010138_2108442 join2108442_2206746

private theorem join1813530_2206746 : Segment 1813530 393216 (-63) (-98) 0 :=
  @Segment.join 1813530 196608 196608 (-63) (-101) (-98) 0 0 join1813530_2010138 join2010138_2206746

theorem checked_1813530_2206746 : Segment 1813530 393216 (-63) (-98) 0 := join1813530_2206746

end FujiiPaper.PrimeBits
