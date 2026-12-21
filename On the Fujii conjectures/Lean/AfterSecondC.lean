import CountCertificate

namespace FujiiPaper.PrimeBits
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem part1420314 : Segment 1420314 32768 (-105) (-118) 0 :=
  count_segment% 1420314 32768 105

private theorem part1453082 : Segment 1453082 32768 (-118) (-124) 0 :=
  count_segment% 1453082 32768 118

private theorem part1485850 : Segment 1485850 32768 (-124) (-122) 0 :=
  count_segment% 1485850 32768 124

private theorem part1518618 : Segment 1518618 32768 (-122) (-102) 0 :=
  count_segment% 1518618 32768 122

private theorem part1551386 : Segment 1551386 32768 (-102) (-94) 0 :=
  count_segment% 1551386 32768 102

private theorem part1584154 : Segment 1584154 32768 (-94) (-55) 0 :=
  count_segment% 1584154 32768 94

private theorem part1616922 : Segment 1616922 32768 (-55) (-64) 0 :=
  count_segment% 1616922 32768 55

private theorem part1649690 : Segment 1649690 32768 (-64) (-91) 0 :=
  count_segment% 1649690 32768 64

private theorem part1682458 : Segment 1682458 32768 (-91) (-67) 0 :=
  count_segment% 1682458 32768 91

private theorem part1715226 : Segment 1715226 32768 (-67) (-66) 0 :=
  count_segment% 1715226 32768 67

private theorem part1747994 : Segment 1747994 32768 (-66) (-92) 0 :=
  count_segment% 1747994 32768 66

private theorem part1780762 : Segment 1780762 32768 (-92) (-63) 0 :=
  count_segment% 1780762 32768 92

private theorem join1453082_1518618 : Segment 1453082 65536 (-118) (-122) 0 :=
  @Segment.join 1453082 32768 32768 (-118) (-124) (-122) 0 0 part1453082 part1485850

private theorem join1420314_1518618 : Segment 1420314 98304 (-105) (-122) 0 :=
  @Segment.join 1420314 32768 65536 (-105) (-118) (-122) 0 0 part1420314 join1453082_1518618

private theorem join1551386_1616922 : Segment 1551386 65536 (-102) (-55) 0 :=
  @Segment.join 1551386 32768 32768 (-102) (-94) (-55) 0 0 part1551386 part1584154

private theorem join1518618_1616922 : Segment 1518618 98304 (-122) (-55) 0 :=
  @Segment.join 1518618 32768 65536 (-122) (-102) (-55) 0 0 part1518618 join1551386_1616922

private theorem join1420314_1616922 : Segment 1420314 196608 (-105) (-55) 0 :=
  @Segment.join 1420314 98304 98304 (-105) (-122) (-55) 0 0 join1420314_1518618 join1518618_1616922

private theorem join1649690_1715226 : Segment 1649690 65536 (-64) (-67) 0 :=
  @Segment.join 1649690 32768 32768 (-64) (-91) (-67) 0 0 part1649690 part1682458

private theorem join1616922_1715226 : Segment 1616922 98304 (-55) (-67) 0 :=
  @Segment.join 1616922 32768 65536 (-55) (-64) (-67) 0 0 part1616922 join1649690_1715226

private theorem join1747994_1813530 : Segment 1747994 65536 (-66) (-63) 0 :=
  @Segment.join 1747994 32768 32768 (-66) (-92) (-63) 0 0 part1747994 part1780762

private theorem join1715226_1813530 : Segment 1715226 98304 (-67) (-63) 0 :=
  @Segment.join 1715226 32768 65536 (-67) (-66) (-63) 0 0 part1715226 join1747994_1813530

private theorem join1616922_1813530 : Segment 1616922 196608 (-55) (-63) 0 :=
  @Segment.join 1616922 98304 98304 (-55) (-67) (-63) 0 0 join1616922_1715226 join1715226_1813530

private theorem join1420314_1813530 : Segment 1420314 393216 (-105) (-63) 0 :=
  @Segment.join 1420314 196608 196608 (-105) (-55) (-63) 0 0 join1420314_1616922 join1616922_1813530

theorem checked_1420314_1813530 : Segment 1420314 393216 (-105) (-63) 0 := join1420314_1813530

end FujiiPaper.PrimeBits
