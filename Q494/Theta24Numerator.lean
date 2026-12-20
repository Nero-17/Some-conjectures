import Q494.Theta24Rows
import Q494.Theta24Deriv
noncomputable section
namespace Q494
def thetaNum : thetaAnalytic :=
  thetaA*thetaB - thetaDeriv thetaA*thetaB + thetaA*thetaDeriv thetaB

def thetaXNum : thetaAnalytic :=
  thetaA^2 + 6*thetaQ*(thetaA*thetaB) + 25*thetaQ^2*thetaB^2

end Q494

