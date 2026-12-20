import Mathlib

namespace Q494.Eta.PhiCert

abbrev E := Int × Int
abbrev Row := List E

def plus (x y : E) : E := (x.1+y.1, x.2+y.2)
def times (x y : E) : E :=
  (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1-x.2*y.2)

def addRows {α : Type} (f : α → α → α) : List α → List α → List α
  | [], b => b
  | a, [] => a
  | x::a, y::b => f x y :: addRows f a b

def conv {α : Type} (zero : α) (f g : α → α → α) :
    List α → List α → List α
  | [], _ => []
  | x::a, b => addRows f (b.map (g x)) (zero :: conv zero f g a b)

def zMul (a b : Row) : Row := (conv (0,0) plus times a b).take 13
def yMul := conv ([] : Row) (addRows plus) zMul

def coeffs : List Int :=
  [1,4,22,56,177,352,870,1584,3412,5952,11442,19240,34377]

-- z^d X(ζ^j z^d), retaining degrees 0 through 12.
def series (d j : Nat) : Row :=
  (List.range 13).map fun k =>
    if k % d = 0 then
      let a := coeffs[k / d]?.getD 0
      match (j * (k / d + 2)) % 3 with
      | 0 => (a,0)
      | 1 => (0,a)
      | _ => (-a,-a)
    else (0,0)

def mono (d : Nat) : Row := List.replicate d (0,0) ++ [(1,0)]
def scale (c : Int) (a : Row) : Row := a.map (times (c,0))
def factor (d j : Nat) : List Row := [scale (-1) (series d j), mono d]

def productRows : List Row :=
  yMul (yMul (factor 9 0) (factor 1 0)) (yMul (factor 1 1) (factor 1 2))

def xPow : Nat → Row
  | 0 => mono 0
  | n+1 => zMul (series 3 0) (xPow n)

-- Φ grouped by increasing Y degree, each row in increasing X degree.
def phi : List (List Int) :=
  [[20736,-6912,864,-48,1],[-6912,-9568,288,18],
   [864,288,387,12],[-48,18,12,-1],[1]]

def phiRows : List Row :=
  phi.map fun row => row.zipIdx.foldl (fun acc p =>
    addRows plus acc (scale p.1 (zMul (mono (12-3*p.2)) (xPow p.2)))) []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem principal_part : productRows = phiRows := by decide +kernel

end Q494.Eta.PhiCert
