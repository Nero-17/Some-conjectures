import Mathlib

namespace Q494.Eta.XCert

-- Lists are in ascending degree, modulo q^13.
def unitJet : List ℤ := 1 :: List.replicate 12 0

def factor (a : List ℤ) (d : ℕ) : List ℤ :=
  if 12 < d then a else
    List.zipWith (fun x y => x - y) a (List.replicate d 0 ++ a)

def euler (m : ℕ) : ℕ → List ℤ
  | 0 => unitJet
  | n + 1 => factor (euler m n) (m * (n + 1))

theorem stable {m n : ℕ} (hm : 1 ≤ m) (hn : 12 ≤ n) :
    euler m n = euler m 12 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hd : 12 < m * (n + 1) := by
      calc
        12 < 1 * (n + 1) := by omega
        _ ≤ m * (n + 1) := Nat.mul_le_mul_right _ hm
    rw [euler, factor, if_pos hd, ih]

def conv (a b : List ℤ) : List ℤ :=
  (List.range 13).map fun n =>
    ((List.range (n + 1)).map fun i =>
      a.getD i 0 * b.getD (n - i) 0).sum

def numerator (n : ℕ) : List ℤ :=
  let a := conv (euler 1 n) (euler 2 n)
  conv a a

def denominator (n : ℕ) : List ℤ :=
  let b := conv (euler 5 n) (euler 10 n)
  conv b b

def qX : List ℤ :=
  [1,4,22,56,177,352,870,1584,3412,5952,11442,19240,34377]

-- For u = A/(qB), clear AB in qX = A/B + 6q + 25q²B/A.
def cleared (a b : List ℤ) : Prop :=
  conv qX (conv a b) =
    List.zipWith (fun x y => x + y) (conv a a)
      (List.zipWith (fun x y => 6 * x + 25 * y)
        (0 :: conv a b) (0 :: 0 :: conv b b))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem eta_X_expansion {n : ℕ} (hn : 12 ≤ n) :
    cleared (numerator n) (denominator n) := by
  unfold numerator denominator
  rw [stable (m := 1) (by decide) hn, stable (m := 2) (by decide) hn,
    stable (m := 5) (by decide) hn, stable (m := 10) (by decide) hn]
  unfold cleared
  decide +kernel

end Q494.Eta.XCert
