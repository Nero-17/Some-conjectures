import Mathlib

namespace Q494.Eta.Theta24Cert

def unitJet : List ℤ := 1 :: List.replicate 18 0

def add (a b : List ℤ) : List ℤ :=
  (List.range 19).map fun i => a.getD i 0 + b.getD i 0

def sub (a b : List ℤ) : List ℤ :=
  (List.range 19).map fun i => a.getD i 0 - b.getD i 0

def scale (k : ℤ) (a : List ℤ) : List ℤ :=
  (List.range 19).map fun i => k * a.getD i 0

def delta (a : List ℤ) : List ℤ :=
  (List.range 19).map fun (i : ℕ) => (i : ℤ) * a.getD i 0

def shift (a : List ℤ) : List ℤ := 0 :: a

def factor (a : List ℤ) (d : ℕ) : List ℤ :=
  sub a (List.replicate d 0 ++ a)

def euler (m : ℕ) : ℕ → List ℤ
  | 0 => unitJet
  | n + 1 => factor (euler m n) (m * (n + 1))

def conv (a b : List ℤ) : List ℤ :=
  (List.range 19).map fun n =>
    ((List.range (n + 1)).map fun i =>
      a.getD i 0 * b.getD (n - i) 0).sum

def square (a : List ℤ) := conv a a

def numerator := square (conv (euler 1 19) (euler 2 19))
def denominator := square (conv (euler 5 19) (euler 10 19))

def cleared (a b : List ℤ) : Prop :=
  let d := add (sub (conv a b) (conv (delta a) b)) (conv a (delta b))
  let c := conv (add (add (square a) (scale 6 (shift (conv a b))))
    (scale 25 (shift (shift (square b))))) (conv a b)
  square (square d) = conv (square c) c

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
theorem rows : cleared numerator denominator := by
  unfold cleared
  decide +kernel

end Q494.Eta.Theta24Cert
