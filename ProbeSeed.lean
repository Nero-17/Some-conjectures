import Std

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

namespace Sun.Sieve

def limit : Nat := 10160453
def width : Nat := 10160480
def modulus : Nat := 1 <<< width
def lowMask : Nat := (1 <<< (limit + 1)) - 1
def laneMask : Nat := (1 <<< 32) - 1

/-- Candidates are checked by coverage of the low 3188 bits. -/
def factors : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
   47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
   523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
   617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
   709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
   811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
   907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
   1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
   1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
   1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
   1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493,
   1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
   1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699,
   1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
   1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
   1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029,
   2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137,
   2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
   2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357,
   2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459,
   2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
   2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693,
   2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791,
   2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
   2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023,
   3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
   3169, 3181, 3187]

/-- The positions 2d through (m+1)d, spaced by d. -/
def multiples : Nat → Nat → Nat → Nat
  | 0, d, m => if m = 1 then 1 <<< (2 * d) else 0
  | fuel + 1, d, m =>
    if m = 0 then 0
    else if m = 1 then 1 <<< (2 * d)
    else
      let half := multiples fuel d ((m + 1) / 2)
      half ||| (half <<< (d * (m / 2)))

def factorMask (d : Nat) : Nat := multiples 23 d (limit / d - 1)

def M : Nat := factors.foldr (fun d acc => factorMask d ||| acc) 0
def W : Nat := factors.foldr (fun d acc => (1 <<< d) ||| acc) 0
def P : Nat := lowMask ^^^ (3 ||| M)
def X : Nat := P % (1 <<< 8960454)
def U : Nat := (modulus - 1) / laneMask
def top : Nat := U <<< 31

def readBit (a i : Nat) : Nat := (a >>> i) &&& 1
def lane (a i : Nat) : Nat := (a >>> (32 * i)) &&& laneMask
def primeLane (r : Nat) : Nat := (P >>> r) &&& U

def blockCounts : Nat → Nat
  | 0 => 0
  | r + 1 => blockCounts r + primeLane r

def H : Nat :=
  let c := blockCounts 32
  (((c <<< width) - c) / laneMask) % modulus

def T : Nat → Nat
  | 0 => (H <<< 32) % modulus
  | r + 1 => T r + primeLane r

def Q (r : Nat) : Nat := (X >>> r) &&& U

def Y (r : Nat) : Nat :=
  T (r + 1) + (T (r + 1) >>> 1200000) + 5 * U + (Q r <<< 26)

def Z (r : Nat) : Nat :=
  (U <<< 26) + 2 * (T (r + 1) >>> 600000)

def F (r : Nat) : Nat := Z r - Y r

abbrev Row (r : Nat) : Prop :=
  F r + Y r = Z r ∧ (F r &&& top) = 0 ∧ (T (r + 1) &&& top) = 0

def rows : Nat → Bool
  | 0 => true
  | r + 1 => rows r && decide (Row r)

abbrev Readings : Prop :=
  readBit P 7549211 = 1 ∧
  lane (T 28) 235912 = 511371 ∧
  lane (T 28) 254662 = 549092 ∧
  lane (T 28) 273412 = 586808 ∧
  lane (F 27) 235912 = 0 ∧
  lane (Y 27) 235912 = 68207048 ∧
  lane (Z 27) 235912 = 68207048

abbrev Setup : Prop :=
  factors.all (fun d => decide (2 ≤ d)) = true ∧
  ((3 ||| M ||| W) % (1 <<< 3188)) = (1 <<< 3188) - 1 ∧
  U = (1 + (U <<< 32)) % modulus ∧
  T 0 = (T 32 <<< 32) % modulus ∧
  (T 0 &&& top) = 0 ∧
  readBit P 8960453 = 1 ∧ lane (T 6) 280014 = 600000 ∧
  readBit P 5 = 1 ∧ lane (T 6) 0 = 3 ∧
  lane (T 12) 0 = 5 ∧ lane (T 18) 0 = 7

abbrev Receipt : Prop := rows 32 = true ∧ Readings ∧ Setup

theorem row_of_rows {n r : Nat} (hr : r < n) (h : rows n = true) : Row r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rows, Bool.and_eq_true] at h
    by_cases he : r = n
    · subst r
      exact of_decide_eq_true h.2
    · exact ih (by omega) h.1

abbrev Differences (a b c : Nat) : Prop :=
  (b : Int) - a = 37721 ∧ (c : Int) - b = 37716 ∧
  ((b : Int) - a) - ((c : Int) - b) = 5

theorem differences_of_counts {a b c : Nat}
    (ha : a = 511371) (hb : b = 549092) (hc : c = 586808) :
    Differences a b c := by
  subst a
  subst b
  subst c
  decide +kernel

abbrev Selected : Prop :=
  Row 27 ∧ Readings ∧
  Differences (lane (T 28) 235912) (lane (T 28) 254662) (lane (T 28) 273412)

theorem selectedOfReceipt (h : Receipt) : Selected := by
  exact ⟨row_of_rows (r := 27) (n := 32) (by decide +kernel) h.1, h.2.1,
    differences_of_counts h.2.1.2.1 h.2.1.2.2.1 h.2.1.2.2.2.1⟩

-- The only full-width kernel evaluation.
theorem raw_check : Receipt := by
  decide +kernel

-- Downstream projection from all 32 residues to the signed excess at 7549211.
theorem probe : Selected := selectedOfReceipt raw_check

end Sun.Sieve
