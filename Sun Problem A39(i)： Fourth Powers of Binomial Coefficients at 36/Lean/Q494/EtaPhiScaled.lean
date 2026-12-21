import Q494.EtaPhiY
import Q494.Newton

namespace Q494.Eta.PhiCert

variable {R : Type*} [CommRing R] (w z y : R)

def scaledPhi (z x y : R) : R :=
  x^4 + z^12*y^4 - z^3*x^3*y^3 + 12*x^2*y^2*(z^3*x+z^6*y)
  + 18*y*(z^3*x^3+z^9*x*y^2) - 48*(z^3*x^3+z^12*y^3)
  + 387*z^6*x^2*y^2 + 288*y*(z^6*x^2+z^9*x*y)
  + 864*(z^6*x^2+z^12*y^2) - 9568*z^9*x*y - 6912*(z^9*x+z^12*y) + 20736*z^12

theorem scaledPhi_eq (x : R) :
    scaledPhi z (z^3*x) y = z^12 * Newton.phi x y := by
  unfold scaledPhi Newton.phi
  ring

theorem evalRow_xPow (hw : w^2+w+1 = 0) (hz : z^13 = 0) (n : ℕ) :
    evalRow w z (xPow n) = evalRow w z (series 3 0) ^ n := by
  induction n with
  | zero => rw [xPow, evalRow_mono, pow_zero, pow_zero]
  | succ n ih => rw [xPow, evalRow_zMul w z hw hz, ih, pow_succ']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem evalY_phiRows (hw : w^2+w+1 = 0) (hz : z^13 = 0) :
    evalY w z y phiRows = scaledPhi z (evalRow w z (series 3 0)) y := by
  have hrows : phiRows = [
    (addRows plus (addRows plus (addRows plus (addRows plus (addRows plus [] (scale (20736) (zMul (mono 12) (xPow 0)))) (scale (-6912) (zMul (mono 9) (xPow 1)))) (scale (864) (zMul (mono 6) (xPow 2)))) (scale (-48) (zMul (mono 3) (xPow 3)))) (scale (1) (zMul (mono 0) (xPow 4)))),
    (addRows plus (addRows plus (addRows plus (addRows plus [] (scale (-6912) (zMul (mono 12) (xPow 0)))) (scale (-9568) (zMul (mono 9) (xPow 1)))) (scale (288) (zMul (mono 6) (xPow 2)))) (scale (18) (zMul (mono 3) (xPow 3)))),
    (addRows plus (addRows plus (addRows plus (addRows plus [] (scale (864) (zMul (mono 12) (xPow 0)))) (scale (288) (zMul (mono 9) (xPow 1)))) (scale (387) (zMul (mono 6) (xPow 2)))) (scale (12) (zMul (mono 3) (xPow 3)))),
    (addRows plus (addRows plus (addRows plus (addRows plus [] (scale (-48) (zMul (mono 12) (xPow 0)))) (scale (18) (zMul (mono 9) (xPow 1)))) (scale (12) (zMul (mono 6) (xPow 2)))) (scale (-1) (zMul (mono 3) (xPow 3)))),
    (addRows plus [] (scale (1) (zMul (mono 12) (xPow 0))))] := by rfl
  rw [hrows]
  have hnil : evalRow w z [] = 0 := by rfl
  simp only [evalY, evalRow_add, evalRow_scale, evalRow_zMul w z hw hz,
    evalRow_mono, evalRow_xPow w z hw hz, hnil]
  unfold scaledPhi
  norm_num
  <;> ring

theorem jet_identity (hw : w^2+w+1 = 0) (hz : z^13 = 0) :
    evalY w z y productRows = scaledPhi z (evalRow w z (series 3 0)) y := by
  rw [principal_part, evalY_phiRows w z y hw hz]

end Q494.Eta.PhiCert
