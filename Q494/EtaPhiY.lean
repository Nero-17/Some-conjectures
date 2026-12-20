import Q494.EtaPhiEval

namespace Q494.Eta.PhiCert

variable {R : Type*} [CommRing R] (w z y : R)

def evalY : List Row → R
  | [] => 0
  | a :: as => evalRow w z a + y * evalY as

theorem evalY_add (a b : List Row) :
    evalY w z y (addRows (addRows plus) a b) =
      evalY w z y a + evalY w z y b := by
  induction a generalizing b with
  | nil => simp [addRows, evalY]
  | cons x xs ih =>
    cases b with
    | nil => simp [addRows, evalY]
    | cons u us =>
      rw [addRows, evalY, evalRow_add, ih, evalY, evalY]
      ring

theorem evalY_map (hw : w^2 + w + 1 = 0) (hz : z^13 = 0) (a : Row)
    (b : List Row) :
    evalY w z y (b.map (zMul a)) = evalRow w z a * evalY w z y b := by
  induction b with
  | nil => simp [evalY]
  | cons u us ih =>
    rw [List.map_cons, evalY, evalRow_zMul w z hw hz, ih, evalY]
    ring

theorem evalY_yMul (hw : w^2 + w + 1 = 0) (hz : z^13 = 0)
    (a b : List Row) :
    evalY w z y (yMul a b) = evalY w z y a * evalY w z y b := by
  unfold yMul
  induction a with
  | nil => simp [conv, evalY]
  | cons x xs ih =>
    have h0 : evalRow w z [] = 0 := by rfl
    rw [conv, evalY_add, evalY_map w z y hw hz, evalY, h0, ih, evalY]
    ring

theorem evalY_factor (d j : ℕ) :
    evalY w z y (factor d j) = z ^ d * y - evalRow w z (series d j) := by
  rw [factor, evalY, evalY, evalY, evalRow_scale, evalRow_mono]
  simp only [Int.cast_neg, Int.cast_one]
  ring

theorem evalY_productRows (hw : w^2 + w + 1 = 0) (hz : z^13 = 0) :
    evalY w z y productRows =
      ((z^9 * y - evalRow w z (series 9 0)) *
       (z^1 * y - evalRow w z (series 1 0))) *
      ((z^1 * y - evalRow w z (series 1 1)) *
       (z^1 * y - evalRow w z (series 1 2))) := by
  simp only [productRows, evalY_yMul w z y hw hz, evalY_factor]

end Q494.Eta.PhiCert
