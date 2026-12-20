import Q494.Theta24CertJoin

namespace Q494.Eta.Theta24Cert

def qXCoeffs : List ℤ := [1, 4, 22, 56, 177, 352, 870, 1584, 3412, 5952, 11442, 19240, 34377, 56256, 95560, 151824, 247965, 385024, 609756]
def thetaCoeffs : List ℤ := [1, 2, 10, 8, 26, 2, 40, 16, 58, 26, 10, 24, 104, 28, 80, 8, 122, 36, 130]
def qInvHCoeffs : List ℤ := [1, 2, 8, 12, 31, 52, 108, 176, 324, 516, 892, 1388, 2283, 3472, 5500, 8224, 12637, 18596, 27872]

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem qX_rows :
    conv qXCoeffs (conv numerator denominator) =
      add (add (square numerator) (scale 6 (shift (conv numerator denominator))))
        (scale 25 (shift (shift (square denominator)))) := by
  decide +kernel

theorem theta_rows :
    conv thetaCoeffs (conv numerator denominator) =
      add (sub (conv numerator denominator) (conv (delta numerator) denominator))
        (conv numerator (delta denominator)) := by
  decide +kernel

theorem qInvH_rows : conv qInvHCoeffs thetaCoeffs = qXCoeffs := by
  decide +kernel

theorem qInvH_eval {R : Type*} [CommRing R] {q : R} (hq : q^19 = 0) :
    eval q qInvHCoeffs * eval q thetaCoeffs = eval q qXCoeffs := by
  rw [← eval_conv hq, qInvH_rows]

end Q494.Eta.Theta24Cert
