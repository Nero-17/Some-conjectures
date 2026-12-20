import Q494.EtaPhiCert

namespace Q494.Eta.PhiCert

variable {R : Type*} [CommRing R] (w z : R)

def evalE (x : E) : R := (x.1 : R) + (x.2 : R) * w

def evalRow : Row → R
  | [] => 0
  | a :: t => evalE w a + z * evalRow t

theorem evalE_plus (a b : E) :
    evalE w (plus a b) = evalE w a + evalE w b := by
  simp only [evalE, plus, Int.cast_add]
  ring

theorem evalE_times (hw : w^2+w+1=0) (a b : E) :
    evalE w (times a b) = evalE w a * evalE w b := by
  simp only [evalE, times, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination - (a.2 : R) * (b.2 : R) * hw

theorem evalRow_add (a b : Row) :
    evalRow w z (addRows plus a b) = evalRow w z a + evalRow w z b := by
  induction a generalizing b with
  | nil => simp [addRows, evalRow]
  | cons x xs ih =>
    cases b with
    | nil => simp [addRows, evalRow]
    | cons y ys =>
      rw [addRows, evalRow, evalE_plus, ih, evalRow, evalRow]
      ring

theorem evalRow_scale (c : Int) (a : Row) :
    evalRow w z (scale c a) = (c : R) * evalRow w z a := by
  unfold scale
  induction a with
  | nil => simp [evalRow]
  | cons x xs ih =>
    rw [List.map_cons, evalRow, ih, evalRow]
    simp [evalE, times]
    <;> ring

theorem evalRow_mono (n : Nat) :
    evalRow w z (mono n) = z^n := by
  unfold mono
  induction n with
  | zero => simp [evalRow, evalE]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, evalRow, ih, pow_succ]
    simp [evalE, mul_comm]

theorem evalRow_map_times (hw : w^2+w+1=0) (x : E) (b : Row) :
    evalRow w z (b.map (times x)) = evalE w x * evalRow w z b := by
  induction b with
  | nil => simp [evalRow]
  | cons y ys ih =>
    rw [List.map_cons, evalRow, ih, evalE_times w hw, evalRow]
    ring

theorem evalRow_conv (hw : w^2+w+1=0) (a b : Row) :
    evalRow w z (conv (0,0) plus times a b) = evalRow w z a * evalRow w z b := by
  induction a with
  | nil => simp [conv, evalRow]
  | cons x xs ih =>
    rw [conv, evalRow_add, evalRow_map_times w z hw, evalRow, ih, evalRow]
    simp [evalE]
    <;> ring

theorem evalRow_split (n : Nat) (a : Row) :
    evalRow w z a = evalRow w z (a.take n) + z^n * evalRow w z (a.drop n) := by
  induction n generalizing a with
  | zero => simp [evalRow]
  | succ n ih =>
    cases a with
    | nil => simp [evalRow]
    | cons x xs =>
      rw [List.take_succ_cons, List.drop_succ_cons, evalRow, evalRow, ih xs, pow_succ]
      ring

theorem evalRow_zMul (hw : w^2+w+1=0) (hz : z^13=0) (a b : Row) :
    evalRow w z (zMul a b) = evalRow w z a * evalRow w z b := by
  have h := evalRow_split w z 13 (conv (0,0) plus times a b)
  rw [hz, zero_mul, add_zero, evalRow_conv w z hw] at h
  exact h.symm

end Q494.Eta.PhiCert
